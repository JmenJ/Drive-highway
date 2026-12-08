assert(game.PlaceId == 120511086614436, "This script is for DRIVE: Highway.")
local env = getgenv and getgenv() or _G
if type(env.LunyxDriveStop) == "function" then env.LunyxDriveStop() end

local Players = game:GetService("Players")
local RS = game:GetService("ReplicatedStorage")
local RunService = game:GetService("RunService")
local UIS = game:GetService("UserInputService")
local SoundService = game:GetService("SoundService")
local player = Players.LocalPlayer
local guiParent = player:WaitForChild("PlayerGui")
local modules = RS:WaitForChild("Modules"):WaitForChild("Game")
local racer = modules:WaitForChild("Racer")
local highway = racer:WaitForChild("Highway")
local shared = RS:WaitForChild("Shared")
local State = require(shared:WaitForChild("VehicleState"))
local Rules = require(shared:WaitForChild("ScoreRules"))
local ServerRules = require(shared:WaitForChild("ServerRules"))
local Config = require(shared:WaitForChild("Config"))
local Traffic = require(shared:WaitForChild("Traffic"))
local Score = require(modules:WaitForChild("Score"):WaitForChild("ScoreClient"))
local Controls = require(racer:WaitForChild("Input"):WaitForChild("Controls"))
local Road = require(highway:WaitForChild("Road"))
local RoadConfig = require(highway:WaitForChild("Config"))
local Front = require(modules:WaitForChild("UI"):WaitForChild("FrontEndUI"))
local Daily = require(modules:WaitForChild("Store"):WaitForChild("DailyLoginClient"))
local heat = Score.streetHeat
assert(type(heat) == "table" and type(heat.add) == "function", "Score API changed.")
assert(type(Controls.placeAt) == "function" and type(Road.nearestS) == "function",
    "Driving API changed.")

local alive, farming, boost, autoDaily = true, false, true, true
local aggressive = false
local shoulderEnabled = false
local speedSteps = {90, 120, 150, 180, 210, 240}
local speedIndex = 6
local targetMph = speedSteps[speedIndex]
local links, buttons = {}, {}
local previousPilot, pilot
local laneSide, travelDir, lastS
local detectedMaxLane = RoadConfig.LANES_PER_SIDE
local narrowingHoldUntil = 0
local laneCooldownUntil = {}
local shoulderScanAt = 0
local shoulderRayClear = false
local shoulderBlockedUntil = 0
local lastShoulderBlockLogAt = -10
local shoulderEnteredAt = nil
local shoulderCooldownUntil = 0
local prevSteer = 0
local activePlan = nil
local planAt, recoverAt, spawnAt = 0, 0, -20
local stuck, tickAt, uiAt, dailyAt = 0, 0, 0, -30
local baseline = tonumber(heat.profile.credits) or 0
local farmBaseline, farmStarted, lastConfirmedAt = baseline, os.clock(), os.clock()
local observedCredits = baseline
local note = "Ready. Enable Auto farm."
local records, recordCount = {}, 0
local trafficValid = false

-- Продольные профили (стадов/с²). Откалиброваны под реальный замер (~52 стадов/с² на полном тормозе).
-- После прогона "Brake cal" обновите значения по CAL_SUM в lunyx_diag.txt.
local DECEL_GAS = 0
local DECEL_COAST = 5
local DECEL_LIGHT = 24
local DECEL_HARD = 42
local DECEL_FULL = 58
local STREAK_FLOOR_MPH = math.max(47, (tonumber(Rules.STREAK_SLOW_MPH) or 44) + 3)

local CAL_STEPS = {
    {name = "COAST", brk = 0.00},
    {name = "BRK45", brk = 0.45},
    {name = "BRK85", brk = 0.85},
    {name = "BRK100", brk = 1.00},
}
local calEnabled = false
local calIdx = 1
local calState = nil -- {lane, t0, v0, lastSampleT, lastV, v03, t03, v06, t06}

-- Настройки звука
local worldGroup = SoundService:FindFirstChild("Mix_World")
local musicGroup = SoundService:FindFirstChild("Music")
local racerMix = SoundService:FindFirstChild("RacerMix")
local racerOut = racerMix and (racerMix:FindFirstChild("Out") or racerMix:FindFirstChild("Master"))
local baseWorldVol = worldGroup and worldGroup.Volume or 0.79
local baseRacerVol = racerOut and racerOut.Volume or 1.0
local baseMusicVol = musicGroup and musicGroup.Volume or 1.86
local worldSteps = {1.0, 0.5, 0.25, 0.1, 0.0}
local musicSteps = {1.0, 1.5, 2.0, 2.5, 3.0, 0.5, 0.0}
local worldVolIdx = 2
local musicVolIdx = 1

local function applyAudio()
    if worldVolIdx ~= 1 then
        local mult = worldSteps[worldVolIdx]
        if racerOut and racerOut.Parent then
            racerOut.Volume = math.clamp(baseRacerVol * mult, 0, 3)
        end
        if worldGroup and worldGroup.Parent then
            worldGroup.Volume = math.clamp(baseWorldVol * mult, 0, 10)
        end
    end
    if musicVolIdx ~= 1 then
        local mult = musicSteps[musicVolIdx]
        if musicGroup and musicGroup.Parent then
            musicGroup.Volume = math.clamp(baseMusicVol * mult, 0, 10)
        end
    end
end

pcall(function() RunService:UnbindFromRenderStep("LunyxAudioOverride") end)
RunService:BindToRenderStep("LunyxAudioOverride", Enum.RenderPriority.Last.Value + 10, applyAudio)

local LOG_FILE = "lunyx_crashes.txt"
local PERF_FILE = "lunyx_perf.txt"
local DIAG_FILE = "lunyx_diag.txt"
local telemetry = {}
local crashHistory = {}
local perfHistory = {}
local diagHistory = {}
local pendingForecasts = {}
local crashCount = 0
local perfCount = 0
local diagCount = 0
local stepId = 0
local startClock = os.clock()
local lastLogSampleAt = 0
local lastCrashAt = -10
local lastPerfAt = -10
local lastSpeedMph = 0
local slowTimer = 0
local laneSwitchTimes = {}
local lastTrackedTargetLane = nil
local touchConn = nil
local touchedChassis = nil
local lastContact = nil

local lastControl = {
    throttle = 0, brake = 0, steer = 0,
    targetLane = 1, curLane = 1,
    latVel = 0, latVelX = 0, x = 0, mySpeed = 0,
    decel = 0, trafficOk = false, edgeGap = 0
}

local function connect(signal, fn)
    local connection = signal:Connect(fn)
    links[#links + 1] = connection
    return connection
end
local function make(class, properties, parent)
    local object = Instance.new(class)
    for key, value in pairs(properties) do object[key] = value end
    object.Parent = parent
    return object
end

local oldGui = guiParent:FindFirstChild("LunyxDrive")
if oldGui then oldGui:Destroy() end
local gui = make("ScreenGui", {Name = "LunyxDrive", ResetOnSpawn = false,
    DisplayOrder = 1000, ZIndexBehavior = Enum.ZIndexBehavior.Sibling}, guiParent)
local panel = make("Frame", {Size = UDim2.fromOffset(310, 712),
    Position = UDim2.new(0, 24, 0.5, -356), BackgroundColor3 = Color3.fromRGB(22, 25, 33),
    BorderSizePixel = 0, Active = true}, gui)
make("UICorner", {CornerRadius = UDim.new(0, 10)}, panel)
local title = make("TextLabel", {Size = UDim2.new(1, -52, 0, 42),
    Position = UDim2.fromOffset(14, 0), Text = "LUNYX / HIGHWAY",
    Font = Enum.Font.GothamBold, TextSize = 16, TextXAlignment = Enum.TextXAlignment.Left,
    TextColor3 = Color3.fromRGB(225, 232, 245), BackgroundTransparency = 1, Active = true}, panel)
local status = make("TextLabel", {Position = UDim2.fromOffset(14, 45),
    Size = UDim2.fromOffset(282, 106), BackgroundTransparency = 1,
    TextColor3 = Color3.fromRGB(161, 188, 209), Font = Enum.Font.Code,
    TextSize = 13, TextXAlignment = Enum.TextXAlignment.Left,
    TextYAlignment = Enum.TextYAlignment.Top, TextWrapped = true, Text = note}, panel)

local function button(text, row, action)
    local b = make("TextButton", {Position = UDim2.fromOffset(14, 157 + row * 36),
        Size = UDim2.fromOffset(282, 30), Text = text, Font = Enum.Font.GothamMedium,
        TextSize = 13, TextColor3 = Color3.fromRGB(233, 238, 245),
        BackgroundColor3 = Color3.fromRGB(39, 46, 60), BorderSizePixel = 0}, panel)
    make("UICorner", {CornerRadius = UDim.new(0, 6)}, b)
    connect(b.Activated, function()
        local ok, err = pcall(action)
        if not ok then note = tostring(err); warn("[Lunyx] " .. note) end
    end)
    buttons[#buttons + 1] = b
    return b
end

local function writeLogFile(filename, text)
    local ok = pcall(function()
        if type(appendfile) == "function" then
            appendfile(filename, text)
        elseif type(writefile) == "function" then
            local existing = ""
            if type(isfile) == "function" and type(readfile) == "function" and isfile(filename) then
                existing = readfile(filename)
            end
            writefile(filename, existing .. text)
        end
    end)
    return ok
end

local function pushDiag(line)
    diagCount = diagCount + 1
    diagHistory[#diagHistory + 1] = line
    if #diagHistory > 40 then
        table.remove(diagHistory, 1)
    end
    writeLogFile(DIAG_FILE, line .. "\n")
end

local function attachTouchListener(root)
    if touchedChassis == root then return end
    if touchConn then
        touchConn:Disconnect()
        touchConn = nil
    end
    touchedChassis = root
    if not root or not root.Parent then return end

    touchConn = root.Touched:Connect(function(hit)
        if not hit or not hit.CanCollide then return end
        if root.Parent and hit:IsDescendantOf(root.Parent) then return end
        if player.Character and hit:IsDescendantOf(player.Character) then return end
        if hit:IsA("Terrain") then return end
        local yDiff = hit.Position.Y - root.Position.Y
        if yDiff < -1.8 then return end

        local parentName = hit.Parent and hit.Parent.Name or "nil"
        lastContact = {
            t = os.clock(),
            obj = parentName .. "." .. hit.Name,
            yDiff = yDiff
        }
    end)
end

local function wrapS(s)
    if type(Traffic.wrap) == "function" then
        local ok, ws = pcall(Traffic.wrap, s)
        if ok and type(ws) == "number" then return ws end
    end
    if type(Road.wrap) == "function" then
        local ok, ws = pcall(Road.wrap, s)
        if ok and type(ws) == "number" then return ws end
    end
    local len = Traffic.LOOP_LENGTH or 230400
    local lo = Traffic.LOOP_S_LO or -2800
    return ((s - lo) % len) + lo
end

local function intervalsOverlap(a1, b1, a2, b2)
    return a1 <= b2 and a2 <= b1
end

local function getSafeMaxLaneAhead(s, mySpeed, extraLookahead)
    local lanes = RoadConfig.LANES_PER_SIDE
    if type(Traffic.CLOSED) ~= "table" then return lanes end

    local dir = travelDir or 1
    local lookahead = math.clamp(mySpeed * 3.2 + (mySpeed * mySpeed) / 180, 520, 1600) + (extraLookahead or 0)
    local len = Traffic.LOOP_LENGTH or 230400
    local lo = Traffic.LOOP_S_LO or -2800
    local hi = lo + len

    local ws = wrapS(s)
    local seg1A, seg1B, seg2A, seg2B
    if dir >= 0 then
        local endS = ws + lookahead
        if endS <= hi then
            seg1A, seg1B = ws, endS
        else
            seg1A, seg1B = ws, hi
            seg2A, seg2B = lo, endS - len
        end
    else
        local startS = ws - lookahead
        if startS >= lo then
            seg1A, seg1B = startS, ws
        else
            seg1A, seg1B = lo, ws
            seg2A, seg2B = startS + len, hi
        end
    end

    for _, zone in ipairs(Traffic.CLOSED) do
        if zone and type(zone.a) == "number" and type(zone.b) == "number" and type(zone.keep) == "number" then
            local hit = intervalsOverlap(seg1A, seg1B, zone.a, zone.b)
            if not hit and seg2A then
                hit = intervalsOverlap(seg2A, seg2B, zone.a, zone.b)
            end
            if hit then
                lanes = math.min(lanes, zone.keep)
            end
        end
    end
    return math.clamp(lanes, 1, RoadConfig.LANES_PER_SIDE)
end

local SHOULDER_LANE = RoadConfig.LANES_PER_SIDE + 1

local function getLaneX(side, lane)
    if lane == SHOULDER_LANE then
        return Road.laneOffset(side, RoadConfig.LANES_PER_SIDE) + side * (RoadConfig.LANE_WIDTH * 0.88)
    end
    return Road.laneOffset(side, math.clamp(lane, 1, RoadConfig.LANES_PER_SIDE))
end

local function checkShoulderClearByRaycast(s, side, mySpeed, now)
    if now - shoulderScanAt < 0.08 then
        return shoulderRayClear and (now >= shoulderBlockedUntil)
    end
    shoulderScanAt = now

    local root = State.chassis
    if not root or not root.Parent then
        shoulderRayClear = false
        return false
    end

    local params = RaycastParams.new()
    params.FilterType = Enum.RaycastFilterType.Exclude
    params.IgnoreWater = true
    pcall(function() params.RespectCanCollide = true end)
    local ignoreList = {root.Parent}
    if player.Character then
        ignoreList[#ignoreList + 1] = player.Character
    end
    params.FilterDescendantsInstances = ignoreList

    local dir = travelDir or 1
    local shX = getLaneX(side, SHOULDER_LANE)
    local maxScan = math.clamp(mySpeed * 3.2 + 220, 500, 850)
    local dists = {-6, 35, 85, 150, 230, 330, 450, 590, 720, maxScan}

    -- Сплошной 3D Blockcast размером с корпус машины (9.5 x 2.4 стада) по дуге обочины:
    -- не имеет слепых щелей между лучами и ловит конусы, блоки дорожных работ, столбы и стены туннелей.
    local useBlockcast = type(workspace.Blockcast) == "function"
    if useBlockcast then
        local boxSize = Vector3.new(9.5, 2.4, 2.0)
        local prevCf, prevPos = nil, nil
        for _, d in ipairs(dists) do
            local cf = Road.surfaceAt(s + dir * d, shX)
            local pos = cf.Position + cf.UpVector * 1.6
            if prevPos and prevCf then
                local delta = pos - prevPos
                local ok, res = pcall(workspace.Blockcast, workspace, prevCf + prevCf.UpVector * 1.6, boxSize, delta, params)
                if ok and res and res.Instance and res.Instance.CanCollide then
                    shoulderRayClear = false
                    shoulderBlockedUntil = now + 1.4
                    if now - lastShoulderBlockLogAt > 3.0 then
                        lastShoulderBlockLogAt = now
                        local pName = res.Instance.Parent and res.Instance.Parent.Name or "nil"
                        pushDiag(string.format("SHLD_BLOCK wrapS=%.0f dist=%.0f obj=%s.%s",
                            wrapS(s), d, pName, res.Instance.Name))
                    end
                    return false
                end
            end
            prevCf, prevPos = cf, pos
        end
    else
        local baseL4 = Road.laneOffset(side, RoadConfig.LANES_PER_SIDE)
        local laneW = RoadConfig.LANE_WIDTH
        local latOffsets = {
            baseL4 + side * (laneW * 0.54),
            baseL4 + side * (laneW * 0.78),
            shX + side * 4.8,
        }
        for _, lx in ipairs(latOffsets) do
            local prevPos = nil
            for _, d in ipairs(dists) do
                local cf = Road.surfaceAt(s + dir * d, lx)
                local pos = cf.Position + cf.UpVector * 1.1
                if prevPos then
                    local res = workspace:Raycast(prevPos, pos - prevPos, params)
                    if res and res.Instance and res.Instance.CanCollide then
                        shoulderRayClear = false
                        shoulderBlockedUntil = now + 1.4
                        if now - lastShoulderBlockLogAt > 3.0 then
                            lastShoulderBlockLogAt = now
                            local pName = res.Instance.Parent and res.Instance.Parent.Name or "nil"
                            pushDiag(string.format("SHLD_BLOCK wrapS=%.0f dist=%.0f obj=%s.%s",
                                wrapS(s), d, pName, res.Instance.Name))
                        end
                        return false
                    end
                end
                prevPos = pos
            end
        end
    end

    -- Проверяем, что под обочиной есть твёрдое покрытие (не обрыв/край эстакады)
    for _, d in ipairs({40, 180}) do
        local cf = Road.surfaceAt(s + dir * d, shX)
        local downRes = workspace:Raycast(cf.Position + cf.UpVector * 2.0, -cf.UpVector * 6.0, params)
        if not downRes then
            shoulderRayClear = false
            shoulderBlockedUntil = now + 1.2
            return false
        end
    end

    shoulderRayClear = true
    return now >= shoulderBlockedUntil
end

local function calcEdgeGap(side, x, maxUsableLane)
    local outerBorderX = Road.laneOffset(side, maxUsableLane) + side * (RoadConfig.LANE_WIDTH * 0.5)
    return (outerBorderX - x) * side - 4.0
end

local function getClosestCarInfo(s, x)
    if not trafficValid then return nil end
    local bestDist = 999
    local info = nil
    for i = 1, recordCount do
        local car = records[i]
        if car and type(car.lateral) == "number" and type(car.dist) == "number" then
            local ds = Road.deltaS(s, car.dist) * (travelDir or 1)
            local dx = car.lateral - x
            local d = math.sqrt(ds * ds + dx * dx)
            if d < bestDist then
                bestDist = d
                info = {
                    id = tonumber(car.id) or -1,
                    ds = ds,
                    dx = dx,
                    speed = tonumber(car.speed) or -1
                }
            end
        end
    end
    return info
end

local function getAheadCarInfo(s, x)
    if not trafficValid then return nil end
    local bestDs = 999
    local info = nil
    for i = 1, recordCount do
        local car = records[i]
        if car and type(car.lateral) == "number" and type(car.dist) == "number" then
            local ds = Road.deltaS(s, car.dist) * (travelDir or 1)
            local dx = car.lateral - x
            if ds >= -5 and math.abs(dx) <= 8.5 and ds < bestDs then
                bestDs = ds
                info = {
                    id = tonumber(car.id) or -1,
                    ds = ds,
                    dx = dx,
                    speed = tonumber(car.speed) or -1
                }
            end
        end
    end
    return info
end

local function getNearbyCarsSummary(s, x)
    if not trafficValid then return "traffic_unavailable" end
    local list = {}
    for i = 1, recordCount do
        local car = records[i]
        if car and type(car.lateral) == "number" and type(car.dist) == "number" then
            local ds = Road.deltaS(s, car.dist) * (travelDir or 1)
            local dx = car.lateral - x
            if ds >= -35 and ds <= 110 and math.abs(dx) <= 45 then
                list[#list + 1] = string.format("[id=%d L%d ds=%+.0f dx=%+.0f spd=%.0f]",
                    tonumber(car.id) or -1, tonumber(car.lane) or 0, ds, dx, tonumber(car.speed) or 0)
            end
        end
    end
    if #list == 0 then return "none" end
    return table.concat(list, " ")
end

local function recordTelemetry(s, x, mph, tMs, curStep)
    local now = os.clock()
    if now - lastLogSampleAt < 0.1 then return end
    lastLogSampleAt = now

    local near = getClosestCarInfo(s, x)
    local ahead = getAheadCarInfo(s, x)
    telemetry[#telemetry + 1] = {
        t = now,
        tMs = tMs,
        step = curStep,
        s = s,
        x = x,
        mph = mph,
        curLane = lastControl.curLane,
        targetLane = lastControl.targetLane,
        maxLane = detectedMaxLane,
        edgeGap = lastControl.edgeGap,
        decel = lastControl.decel,
        trafficOk = lastControl.trafficOk,
        steer = lastControl.steer,
        thr = lastControl.throttle,
        brk = lastControl.brake,
        latVel = lastControl.latVel,
        nearId = near and near.id or -1,
        nearDs = near and near.ds or 999,
        nearDx = near and near.dx or 999,
        nearSpd = near and near.speed or -1,
        aheadId = ahead and ahead.id or -1,
        aheadDs = ahead and ahead.ds or 999,
        aheadDx = ahead and ahead.dx or 999,
        aheadSpd = ahead and ahead.speed or -1
    }
    if #telemetry > 15 then
        table.remove(telemetry, 1)
    end
end

local function logCrash(reasonTag, speedBefore, speedAfter)
    local now = os.clock()
    if now - lastCrashAt < 3.0 then return end
    lastCrashAt = now
    crashCount = crashCount + 1

    local tMsNow = math.floor((now - startClock) * 1000)
    local last = telemetry[#telemetry]
    local cause = reasonTag
    if last then
        local nearTraffic = last.trafficOk and (
            (last.aheadId ~= -1 and last.aheadDs < 38)
            or (math.abs(last.nearDs) < 38 and math.abs(last.nearDx) < 11)
        )
        if not last.trafficOk then
            cause = "TRAFFIC_DATA_LOST"
        elseif nearTraffic then
            if last.curLane ~= last.targetLane then
                cause = "TRAFFIC_DURING_LANE_CHANGE"
            else
                cause = "TRAFFIC_COLLISION"
            end
        elseif last.edgeGap < 1.5 then
            cause = "OUTER_EDGE_OFFSET"
        elseif math.abs(last.latVel) > 20 then
            cause = "SPIN_OR_OVERSTEER"
        end
    end

    local curS = lastS or State.roadDist or 0
    local curX = lastControl.x or 0
    local contactStr = "none"
    if lastContact and (now - lastContact.t) <= 1.5 then
        contactStr = string.format("%s (dt=%.2fs y=%.1f)", lastContact.obj, lastContact.t - now, lastContact.yDiff)
    end

    local lines = {}
    lines[#lines + 1] = "========================================"
    lines[#lines + 1] = string.format("CRASH #%d | %s | t=%dms step=%d | Cause: %s | wrapS=%.0f",
        crashCount, os.date("%H:%M:%S"), tMsNow, stepId, cause, wrapS(curS))
    lines[#lines + 1] = string.format("Mode: %s | Target: %d mph | Drop: %d -> %d mph",
        aggressive and "AGGRESSIVE" or "NORMAL", targetMph, math.floor(speedBefore), math.floor(speedAfter))
    lines[#lines + 1] = "Contact: " .. contactStr
    lines[#lines + 1] = "Cars around impact: " .. getNearbyCarsSummary(curS, curX)
    lines[#lines + 1] = "step  | tMs    | mph | lane->tgt(m) | gap  | dec | thr/brk   | str   | latV  | ahead(id,ds,dx) | near(id,ds,dx)"

    local startIdx = math.max(1, #telemetry - 9)
    for i = startIdx, #telemetry do
        local f = telemetry[i]
        local decelStr = f.trafficOk and string.format("%3d", f.decel) or "N/A"
        local aheadStr = f.aheadId ~= -1
            and string.format("%d,%+.0f,%+.1f", f.aheadId, f.aheadDs, f.aheadDx)
            or "none"
        local nearStr = f.nearId ~= -1
            and string.format("%d,%+.0f,%+.1f", f.nearId, f.nearDs, f.nearDx)
            or "none"
        lines[#lines + 1] = string.format("%5d | %6d | %3d | %d->%d(%d)      | %+4.1f | %s | %.2f/%.2f | %+.2f | %+5.1f | %-15s | %s",
            f.step, f.tMs, math.floor(f.mph), f.curLane, f.targetLane, f.maxLane, f.edgeGap,
            decelStr, f.thr, f.brk, f.steer, f.latVel, aheadStr, nearStr)
    end
    lines[#lines + 1] = ""

    local block = table.concat(lines, "\n") .. "\n"
    crashHistory[#crashHistory + 1] = block
    if #crashHistory > 5 then
        table.remove(crashHistory, 1)
    end
    writeLogFile(LOG_FILE, block)
    note = "Crash #" .. crashCount .. " logged: " .. cause
end

local function releasePilot()
    if Controls.autopilot == pilot then Controls.autopilot = previousPilot end
    previousPilot = nil
end

local function toggleFarm(value)
    farming = value
    if farming then
        previousPilot = Controls.autopilot
        laneSide, travelDir, lastS = nil, nil, nil
        activePlan = nil
        calState = nil
        telemetry = {}
        pendingForecasts = {}
        laneSwitchTimes = {}
        lastTrackedTargetLane = nil
        lastContact = nil
        slowTimer = 0
        lastSpeedMph = 0
        trafficValid = false
        recordCount = 0
        stepId = 0
        startClock = os.clock()
        detectedMaxLane = RoadConfig.LANES_PER_SIDE
        narrowingHoldUntil = 0
        laneCooldownUntil = {}
        shoulderScanAt = 0
        shoulderRayClear = false
        shoulderBlockedUntil = 0
        shoulderEnteredAt = nil
        shoulderCooldownUntil = 0
        prevSteer = 0
        stuck, spawnAt = 0, -20
        farmBaseline = tonumber(heat.profile.credits) or 0
        farmStarted, lastConfirmedAt = os.clock(), os.clock()
        note = "Starting / selecting an owned car..."
    else
        releasePilot()
        note = "Stopped. Manual driving restored."
    end
end

local function recover()
    local root = State.chassis
    if not State.active or not root or not root.Parent then return false end
    local s, x = Road.nearestS(root.Position, lastS or State.roadDist)
    local side = laneSide or (x >= 0 and 1 or -1)
    local safeLane = math.min(activePlan and activePlan.lane1 or 2, getSafeMaxLaneAhead(s, 0))
    local cf = Road.surfaceAt(s + (travelDir or 1) * 25, Road.laneOffset(side, safeLane))
    if (travelDir or 1) < 0 then cf = cf * CFrame.Angles(0, math.pi, 0) end
    local accepted = Controls.placeAt(cf)
    if accepted then recoverAt, stuck, activePlan = os.clock(), 0, nil end
    return accepted
end

local function updateTraffic(s)
    local now = Config.serverTime()
    local dir = travelDir or 1
    local range = math.max(950, targetMph * 6)
    local sMin = dir >= 0 and (s - 240) or (s - range)
    local sMax = dir >= 0 and (s + range) or (s + 240)
    local count = Traffic.carsInRange(sMin, sMax, now, records)
    if type(count) == "number" and count >= 0 and count == count then
        recordCount = math.floor(count)
        trafficValid = true
    else
        recordCount = 0
        trafficValid = false
    end
end

local function getMaxSteerForSpeed(speedMph)
    return math.clamp(1.0 - math.max(0, speedMph - 75) * 0.0040, 0.30, 1.0)
end

local function getEffectiveDecel(decel, v0)
    if decel <= 0 then return 0 end
    if decel == DECEL_COAST then
        -- По FC-логу (шаг 18355, v=267): чистый накат даёт ~4-6 стадов/с²
        return 4.5 + math.max(0, v0 - 140) * 0.015
    end
    -- По FC-логам полного тормоза: ~43 при v=49, ~52 при v=76, ~73 при v=213..257
    local fullAtV = math.clamp(46 + math.max(0, v0 - 70) * 0.13, 44, 70)
    if decel >= DECEL_FULL then
        return fullAtV
    end
    return decel * (fullAtV / DECEL_FULL)
end

local function calcForwardMotion(v0, decel, t)
    if v0 <= 0 or t <= 0 then
        return 0, 0
    end
    local effDecel = getEffectiveDecel(decel, v0)
    if effDecel <= 0 then
        return v0, v0 * t
    end
    local tStop = v0 / effDecel
    if t >= tStop then
        return 0, 0.5 * v0 * tStop
    end
    local vNow = v0 - effDecel * t
    return vNow, (v0 + vNow) * 0.5 * t
end

local function predictStateAt(x0, mySpeed, speedMph, curLatVelX, lane1, decel, isAggro, targetT)
    local x1 = getLaneX(laneSide, lane1)
    local steerScale = getMaxSteerForSpeed(speedMph)
    local maxLatSpeed = (isAggro and 18 or 14) * (0.45 + 0.55 * steerScale)
    local latAccel = (isAggro and 42 or 30) * (0.45 + 0.55 * steerScale)

    local curX = x0
    local simLatV = curLatVelX or 0
    local dt = 0.05
    local t = 0
    while t < targetT do
        local stepDt = math.min(dt, targetT - t)
        t = t + stepDt
        local errX = x1 - curX
        local desiredLatV = math.clamp(errX * 2.4, -maxLatSpeed, maxLatSpeed)
        simLatV = simLatV + math.clamp(desiredLatV - simLatV, -latAccel * stepDt, latAccel * stepDt)
        curX = curX + simLatV * stepDt
    end
    local vNow = calcForwardMotion(mySpeed, decel, targetT)
    return curX, vNow
end

local timeStepsAggro = {0.08, 0.22, 0.40, 0.64, 0.92, 1.25}
local timeStepsNormal = {0.10, 0.26, 0.50, 0.80, 1.12, 1.45, 1.65}

local function simulateTrajectory(s, x, mySpeed, speedMph, curLatVelX, lane1, decel, isAggro, extraFrontBuf)
    local x1 = getLaneX(laneSide, lane1)
    local steerScale = getMaxSteerForSpeed(speedMph)
    local maxLatSpeed = (isAggro and 18 or 14) * (0.45 + 0.55 * steerScale)
    local latAccel = (isAggro and 42 or 30) * (0.45 + 0.55 * steerScale)
    local steps = isAggro and timeStepsAggro or timeStepsNormal
    local extraBuf = extraFrontBuf or 0

    local curX = x
    local simLatV = curLatVelX or 0
    local prevT = 0
    local minClearance = 1000
    local firstHitT = 99
    local safe = true

    for stepIdx = 1, #steps do
        local t = steps[stepIdx]
        local dt = t - prevT
        prevT = t

        local errX = x1 - curX
        local desiredLatV = math.clamp(errX * 2.4, -maxLatSpeed, maxLatSpeed)
        simLatV = simLatV + math.clamp(desiredLatV - simLatV, -latAccel * dt, latAccel * dt)
        curX = curX + simLatV * dt

        local vNow, myDist = calcForwardMotion(mySpeed, decel, t)

        for i = 1, recordCount do
            local car = records[i]
            if car and type(car.lateral) == "number" and type(car.dist) == "number" then
                local carW = tonumber(car.width) or 8.5
                local extraW = (car.changing or (tonumber(car.indicator) or 0) ~= 0) and 1.8 or 0
                local halfLat = carW * 0.5 + 4.9 + extraW

                if math.abs(car.lateral - curX) < halfLat then
                    local ds0 = Road.deltaS(s, car.dist) * travelDir
                    local carDir = (tonumber(car.dir) or travelDir) * travelDir
                    local carSpeed = (tonumber(car.speed) or 70) * carDir
                    local halfLen = (tonumber(car.length) or 20) * 0.5

                    if not (ds0 < -halfLen and carSpeed <= vNow) then
                        local dsT = ds0 + carSpeed * t - myDist
                        local carInTargetLane = math.abs(car.lateral - x1) < halfLat
                        local leavingOldCar = (math.abs(x1 - x) > 3.5) and (not carInTargetLane) and (vNow <= carSpeed + 30)
                        local frontBuf
                        if leavingOldCar then
                            -- Уходим из своей полосы в свободную соседнюю: не применяем entryBuf к машине в старой полосе,
                            -- чтобы не запирать себя за её бампером (баг «нюханья» при свободной L2).
                            frontBuf = halfLen + (isAggro and 12 or 15)
                        else
                            frontBuf = halfLen + (isAggro and 15 or 20) + extraBuf
                        end
                        local rearBuf = (vNow > carSpeed + 10) and (halfLen + (isAggro and 4 or 9)) or ((carSpeed <= vNow) and (halfLen + (isAggro and 6 or 10)) or (halfLen + (isAggro and 15 or 20)))

                        if dsT >= -rearBuf and dsT <= frontBuf then
                            safe = false
                            if t < firstHitT then firstHitT = t end
                            return false, 0, firstHitT, tonumber(car.id) or -1
                        end

                        if dsT > 0 then
                            minClearance = math.min(minClearance, dsT)
                        end
                    end
                end
            end
        end
    end

    -- Проверка бокового слепого пятна при перестроении (включая промежуточную полосу для 2-полосного обхода «вариант B»)
    local isLaneChange = math.abs(x1 - x) > 3.5
    local isTwoLaneSweep = math.abs(x1 - x) > (RoadConfig.LANE_WIDTH * 1.35)
    local midX = (x + x1) * 0.5
    local farClear = 900
    local horizon = steps[#steps]
    local vEnd, finalDist = calcForwardMotion(mySpeed, decel, horizon)
    local aEmerg = math.clamp(46 + math.max(0, vEnd - 70) * 0.13, 44, 68)

    for i = 1, recordCount do
        local car = records[i]
        if car and type(car.lateral) == "number" and type(car.dist) == "number" then
            local carW = tonumber(car.width) or 8.5
            local extraW = (car.changing or (tonumber(car.indicator) or 0) ~= 0) and 1.8 or 0
            local latLim = carW * 0.5 + 4.9 + extraW

            if isTwoLaneSweep and math.abs(car.lateral - midX) < latLim then
                local ds0 = Road.deltaS(s, car.dist) * travelDir
                local carDir = (tonumber(car.dir) or travelDir) * travelDir
                local carSpeed = (tonumber(car.speed) or 70) * carDir
                local halfLen = (tonumber(car.length) or 20) * 0.5
                local closeK = isAggro and 0.12 or 0.16
                local midPullAway = math.max(0, mySpeed - carSpeed) * (isAggro and 0.14 or 0.08)
                local midRear = math.max(halfLen - 3, halfLen + (isAggro and 10 or 16) + math.max(0, carSpeed - mySpeed) * closeK - midPullAway)
                local midAheadPull = math.max(0, carSpeed - mySpeed) * (isAggro and 0.14 or 0.08)
                local midFront = math.max(halfLen + 7, halfLen + (isAggro and 16 or 24) + extraBuf + math.max(0, mySpeed - carSpeed) * closeK - midAheadPull)
                if ds0 >= -midRear and ds0 <= midFront then
                    return false, 0, 0.10, tonumber(car.id) or -1
                end
            end

            if math.abs(car.lateral - x1) < latLim then
                local ds0 = Road.deltaS(s, car.dist) * travelDir
                local carDir = (tonumber(car.dir) or travelDir) * travelDir
                local carSpeed = (tonumber(car.speed) or 70) * carDir
                local halfLen = (tonumber(car.length) or 20) * 0.5

                if isLaneChange then
                    local closeK = isAggro and 0.12 or 0.16
                    local closeMargin = math.max(0, mySpeed - carSpeed) * closeK
                    local aheadPullAway = math.max(0, carSpeed - mySpeed) * (isAggro and 0.14 or 0.08)
                    local sideFront = math.max(halfLen + 6, halfLen + (isAggro and 14 or 24) + extraBuf + closeMargin - aheadPullAway)

                    local rearBlocked = false
                    if ds0 <= sideFront then
                        if mySpeed >= carSpeed and ds0 <= (isAggro and -2 or -6) then
                            -- Мы быстрее машины сбоку и её центр уже позади нашего:
                            -- проверяем её позицию в момент пересечения разметки (t=0.22с), а не статично при t=0.
                            local dsAtCross = ds0 - (mySpeed - carSpeed) * 0.22
                            local crossRearLim = halfLen + (isAggro and 4 or 9)
                            if dsAtCross >= -crossRearLim then
                                rearBlocked = true
                            end
                        else
                            local sideRear = halfLen + (isAggro and 9 or 15) + math.max(0, carSpeed - mySpeed) * closeK
                            if ds0 >= -sideRear then
                                rearBlocked = true
                            end
                        end
                    end
                    if rearBlocked then
                        return false, 0, 0.10, tonumber(car.id) or -1
                    end
                end

                local dsFar = ds0 + carSpeed * horizon - finalDist
                if dsFar > 0 then
                    farClear = math.min(farClear, dsFar)
                    -- Аналитическая RSS-проверка тормозного пути после горизонта.
                    -- В AGGRESSIVE допуск плотнее (0.78 от полного запаса), чтобы не тормозить за 450 стадов.
                    if vEnd > carSpeed + 5 then
                        local dv = vEnd - carSpeed
                        local rssScale = isAggro and 0.78 or 0.95
                        local stopNeed = ((dv * dv) / (2 * aEmerg)) * rssScale
                        local rssBuf = halfLen + (isAggro and 12 or 20) + extraBuf
                        if dsFar < (rssBuf + stopNeed) then
                            return false, 0, horizon, tonumber(car.id) or -1
                        end
                    end
                end
            end
        end
    end

    local standoffDist = mySpeed * (isAggro and 0.34 or 0.68) + (isAggro and 16 or 30)
    local standoffPenalty = 0
    if decel == DECEL_GAS and minClearance < standoffDist then
        standoffPenalty = (standoffDist - minClearance) * (isAggro and 2.2 or 3.2)
    end

    local score = farClear + math.min(minClearance, 220) * 0.65 - decel * 12 - standoffPenalty
    return safe, score, firstHitT, -1
end

local function logPerf(tag, details, s, x, mph, mySpeed, latVelX, evalDecel)
    local now = os.clock()
    if now - lastPerfAt < 4.0 then return end
    if not laneSide or not travelDir then return end
    lastPerfAt = now
    perfCount = perfCount + 1

    local tMsNow = math.floor((now - startClock) * 1000)
    local useDecel = (type(evalDecel) == "number" and evalDecel >= 0) and evalDecel or 0
    local laneSummaries = {}
    local laneW = RoadConfig.LANE_WIDTH * 0.6
    for l = 1, RoadConfig.LANES_PER_SIDE do
        if l > detectedMaxLane then
            laneSummaries[#laneSummaries + 1] = string.format("L%d:CLOSED", l)
        elseif not trafficValid then
            laneSummaries[#laneSummaries + 1] = string.format("L%d:NO_DATA", l)
        else
            local lx = Road.laneOffset(laneSide, l)
            local safe0, score0 = simulateTrajectory(s, x, mySpeed, mph, latVelX, l, useDecel, aggressive)
            local frontD, rearD = 999, 999
            for i = 1, recordCount do
                local car = records[i]
                if car and type(car.lateral) == "number" and type(car.dist) == "number"
                    and math.abs(car.lateral - lx) < laneW then
                    local ds = Road.deltaS(s, car.dist) * travelDir
                    if ds >= 0 then frontD = math.min(frontD, ds)
                    else rearD = math.min(rearD, -ds) end
                end
            end
            laneSummaries[#laneSummaries + 1] = string.format("L%d:%s(f=%.0f,r=%.0f,sc=%.0f)",
                l, safe0 and "OPEN" or "BLOCK", frontD, rearD, score0)
        end
    end

    local lines = {}
    lines[#lines + 1] = "----------------------------------------"
    lines[#lines + 1] = string.format("PERF #%d | %s | t=%dms step=%d | Event: %s | wrapS=%.0f",
        perfCount, os.date("%H:%M:%S"), tMsNow, stepId, tag, wrapS(s))
    lines[#lines + 1] = string.format("Info: %s | Mode: %s | EvalDecel: %d", details, aggressive and "AGGRESSIVE" or "NORMAL", useDecel)
    lines[#lines + 1] = string.format("Speed: %d/%d mph | Lane: %d->%d (max %d, gap=%+.1f) | Decel: %d | Steer: %+.2f",
        math.floor(mph), targetMph, lastControl.curLane, lastControl.targetLane,
        detectedMaxLane, lastControl.edgeGap, lastControl.decel, lastControl.steer)
    lines[#lines + 1] = "Lanes: " .. table.concat(laneSummaries, " | ")
    lines[#lines + 1] = ""

    local block = table.concat(lines, "\n") .. "\n"
    perfHistory[#perfHistory + 1] = block
    if #perfHistory > 10 then
        table.remove(perfHistory, 1)
    end
    writeLogFile(PERF_FILE, block)
end

local function decelToControls(decel, desiredMph, speedMph)
    if decel >= DECEL_FULL then
        return 0, 1.0
    elseif decel >= DECEL_HARD then
        return 0, 0.85
    elseif decel >= DECEL_LIGHT then
        -- Защита стрика x100 (>70 км/ч): ниже 45.5 mph (~73 км/ч) переходим в накат, а между 45.5 и 49 притормаживаем мягко (0.30)
        if speedMph <= 45.5 then
            return 0, 0
        elseif speedMph <= STREAK_FLOOR_MPH + 2 then
            return 0, 0.30
        end
        return 0, 0.45
    elseif decel >= DECEL_COAST then
        if speedMph < STREAK_FLOOR_MPH then
            return 0.28, 0
        end
        return 0, 0
    else
        local err = desiredMph - speedMph
        local thr = math.clamp(0.24 + err * 0.055, 0, 1)
        local brk = 0
        if err < -6 then
            brk = math.clamp((-err - 6) * 0.08, 0, 1)
        end
        return thr, brk
    end
end

local function buildBestPlan(s, x, mySpeed, speedMph, latVelX, curLane, maxUsableLane, isAggro, now)
    local bestPlan = nil
    local bestScore = -1e9

    local shoulderClearAhead = (getSafeMaxLaneAhead(s, mySpeed, 300) == RoadConfig.LANES_PER_SIDE)
    local shoulderRayOk = shoulderEnabled and shoulderClearAhead and checkShoulderClearByRaycast(s, laneSide, mySpeed, now)
    local shoulderWantReturn = shoulderEnteredAt and ((now - shoulderEnteredAt) >= 1.8) or false
    local shoulderOnCooldown = now < shoulderCooldownUntil
    local shoulderPhysOk = shoulderEnabled and isAggro and (maxUsableLane == RoadConfig.LANES_PER_SIDE) and shoulderRayOk and (speedMph <= 165)
    local shoulderCanEnter = shoulderPhysOk and (speedMph <= 155) and (not shoulderOnCooldown)

    -- Если машина физически на обочине (curLane == 5), сохраняем clampedCur = 5,
    -- чтобы при закрытии обочины возвращаться плавно в L4 (minL1 = 4), а не прыгать через 2 полосы в L3!
    local clampedCur = (curLane == SHOULDER_LANE) and SHOULDER_LANE or math.clamp(curLane, 1, maxUsableLane)
    local minL1 = math.min(maxUsableLane, math.max(1, clampedCur - 1))
    local maxL1 = math.min(maxUsableLane, clampedCur + 1)

    local midManeuver = activePlan and math.abs(getLaneX(laneSide, activePlan.lane1) - x) > 2.5
    local laneAge = activePlan and (now - (activePlan.laneChangedAt or activePlan.created or now)) or 99
    local decelAge = activePlan and (now - (activePlan.decelChangedAt or activePlan.created or now)) or 99
    local hardBraking = activePlan and (activePlan.decel >= DECEL_HARD or activePlan.isEscape)
    local laneCommitSec = (hardBraking or midManeuver) and 0.55 or (isAggro and 0.30 or 0.40)
    local decelHoldSec = isAggro and 0.24 or 0.32
    local prevDecel = activePlan and activePlan.decel or DECEL_GAS

    -- Первый эшелон: газ и накат оцениваются вместе, чтобы при сближении машина могла
    -- отпустить газ и откатиться назад вместо прилипания к бамперу.
    -- Оценка открытости всех доступных полос впереди (1 раз на пересчёт, для 2-шагового обзора на пустые L4/L1)
    local laneOpenDist = {}
    local openLaneW = RoadConfig.LANE_WIDTH * 0.6
    for l = 1, maxUsableLane do
        local lx = Road.laneOffset(laneSide, l)
        local fDist = 900
        for i = 1, recordCount do
            local car = records[i]
            if car and type(car.lateral) == "number" and type(car.dist) == "number"
                and math.abs(car.lateral - lx) < openLaneW then
                local ds = Road.deltaS(s, car.dist) * travelDir
                if ds >= -8 then fDist = math.min(fDist, ds) end
            end
        end
        laneOpenDist[l] = fDist
    end
    local curOpenDist = laneOpenDist[math.min(clampedCur, maxUsableLane)] or 0
    -- Вариант B (2-полосный обход): разрешаем начинать 2-полосный манёвр только со спокойного курса
    -- (не в середине другого перестроения и при |latVelX| < 10), чтобы не сцеплять 1->3->4 на latV=28!
    local allowTwoLane = (clampedCur ~= SHOULDER_LANE) and (not midManeuver)
        and (math.abs(latVelX) < 10) and (curOpenDist < (isAggro and 380 or 280))
    if allowTwoLane then
        minL1 = math.min(maxUsableLane, math.max(1, clampedCur - 2))
        maxL1 = math.min(maxUsableLane, clampedCur + 2)
    elseif activePlan and activePlan.lane1 <= maxUsableLane then
        -- Если мы уже завершаем начатый 2-полосный манёвр, не отрезаем его цель
        minL1 = math.min(minL1, activePlan.lane1)
        maxL1 = math.max(maxL1, activePlan.lane1)
    end

    -- Разрешаем обгон по обочине (SHOULDER_LANE) в AGGRESSIVE, только если:
    -- 1) нет сужений впереди (maxUsableLane == LANES_PER_SIDE),
    -- 2) мы уже в крайне правой полосе (L4) или на самой обочине,
    -- 3) впереди в L4 реально есть помеха (< 190 стадов) И соседняя L3 тоже не пустая (< 220) — либо мы уже на обочине завершаем обгон.
    local canUseShoulder = false
    if clampedCur == SHOULDER_LANE and shoulderPhysOk then
        -- Уже на обочине и впереди физически чисто: оставляем L5 как безопасный запас,
        -- чтобы НИКОГДА не бросать машину вслепую в занятую L4 по таймеру (CRASH #7-#11).
        canUseShoulder = true
        maxL1 = SHOULDER_LANE
    elseif shoulderCanEnter and clampedCur == RoadConfig.LANES_PER_SIDE then
        local rightDist = laneOpenDist[RoadConfig.LANES_PER_SIDE] or 900
        local leftOfRightDist = laneOpenDist[math.max(1, RoadConfig.LANES_PER_SIDE - 1)] or 900
        if rightDist < 190 and leftOfRightDist < 220 then
            canUseShoulder = true
            maxL1 = SHOULDER_LANE
        end
    end

    -- Детектор «коробочки» (затупка): впереди близко медленная машина (<95), сбоку рядом машина мешает уйти,
    -- но на трассе есть заметно более пустая полоса. Вместо зависания рядом тормозим (d=24), откатываемся за соседа и объезжаем!
    local boxedIn = false
    if clampedCur ~= SHOULDER_LANE and curOpenDist < 95 and speedMph > 45.5 then
        local bestOtherDist = 0
        for l = 1, maxUsableLane do
            if l ~= clampedCur then
                bestOtherDist = math.max(bestOtherDist, laneOpenDist[l] or 0)
            end
        end
        if bestOtherDist > curOpenDist + 130 then
            local allAdjSideBlocked = true
            local adjList = {}
            if clampedCur > 1 then adjList[#adjList + 1] = clampedCur - 1 end
            if clampedCur < maxUsableLane then adjList[#adjList + 1] = clampedCur + 1 end
            for _, adjL in ipairs(adjList) do
                local adjX = Road.laneOffset(laneSide, adjL)
                local hasSideCar = false
                for i = 1, recordCount do
                    local car = records[i]
                    if car and type(car.lateral) == "number" and type(car.dist) == "number"
                        and math.abs(car.lateral - adjX) < openLaneW then
                        local ds = Road.deltaS(s, car.dist) * travelDir
                        if ds >= -18 and ds <= 32 then
                            hasSideCar = true
                            break
                        end
                    end
                end
                if not hasSideCar then
                    allAdjSideBlocked = false
                    break
                end
            end
            if #adjList > 0 and allAdjSideBlocked then
                boxedIn = true
            end
        end
    end

    local decelTiers = boxedIn and {
        {DECEL_LIGHT},
        {DECEL_HARD},
        {DECEL_FULL},
    } or {
        {DECEL_GAS, DECEL_COAST},
        {DECEL_LIGHT},
        {DECEL_HARD},
        {DECEL_FULL},
    }

    for _, tier in ipairs(decelTiers) do
        local foundSafeInTier = false

        for _, decel in ipairs(tier) do
            -- Гистерезис на отпускание тормоза: не снижать decel раньше decelHoldSec
            -- и требовать дополнительный запас дистанции при возврате к более слабому торможению.
            local steppingDown = activePlan and (decel < prevDecel)
            local lowSpeedRelease = speedMph < (STREAK_FLOOR_MPH + 8)
            local extraBuf = (steppingDown and not lowSpeedRelease) and (isAggro and 10 or 14) or 0

            for l1 = minL1, maxL1 do
                local isSameLane = activePlan and (activePlan.lane1 == l1)
                -- Разрешаем мгновенный сброс тормоза при перестроении в новую свободную полосу или при приближении к порогу стрика
                local holdBlocked = steppingDown and (not lowSpeedRelease) and isSameLane and (decelAge < decelHoldSec)
                if not holdBlocked then
                    local onCooldown = (laneCooldownUntil[l1] or 0) > now and (l1 ~= clampedCur) and (not activePlan or activePlan.lane1 ~= l1)
                    local shoulderSoftBlock = (l1 == SHOULDER_LANE) and shoulderWantReturn and (decel < DECEL_LIGHT)
                    local safe, score = false, 0
                    if not onCooldown and not shoulderSoftBlock then
                        local entryBuf = (activePlan and activePlan.lane1 ~= l1) and (extraBuf + 5) or extraBuf
                        safe, score = simulateTrajectory(s, x, mySpeed, speedMph, latVelX, l1, decel, isAggro, entryBuf)
                    end
                    if safe then
                        foundSafeInTier = true
                        local isShoulder = (l1 == SHOULDER_LANE)
                        local catchingCar = curOpenDist < (isAggro and 380 or 300)
                        local baseChgPen = catchingCar and (isAggro and 8 or 20) or (isAggro and 24 or 40)
                        local changePenalty = math.abs(l1 - curLane) * baseChgPen
                        if isShoulder then
                            -- Штраф за нахождение на обочине: используется только для обгона и сразу возвращает в L4, когда L4 открыта.
                            changePenalty = changePenalty + (shoulderWantReturn and 900 or 480)
                        elseif activePlan and activePlan.lane1 == l1 then
                            local keepBonus = 0
                            if midManeuver then
                                keepBonus = isAggro and 160 or 190
                            elseif decel == DECEL_GAS then
                                keepBonus = catchingCar and (isAggro and 12 or 35) or (isAggro and 80 or 100)
                            end
                            if laneAge < laneCommitSec and (midManeuver or decel == DECEL_GAS) then
                                keepBonus = keepBonus + (isAggro and 140 or 170)
                            end
                            changePenalty = changePenalty - keepBonus
                        end
                        -- Умеренный бонус за сохранение decel (для COAST всего 12, чтобы d=0 всегда выигрывал на пустой дороге)
                        local decelKeepBonus = (activePlan and activePlan.decel == decel) and (decel == DECEL_COAST and 12 or 24) or 0

                        -- 2-шаговый стратегический бонус: если за соседней полосой l1 открывается пустая полоса (например L4 из L2),
                        -- поощряем шаг в сторону l1.
                        local reachBonus = 0
                        if not isShoulder and not midManeuver and l1 ~= clampedCur and curOpenDist < 420 then
                            local stepDir = l1 > clampedCur and 1 or -1
                            local bestBeyond = 0
                            local probe = l1 + stepDir
                            while probe >= 1 and probe <= maxUsableLane do
                                bestBeyond = math.max(bestBeyond, laneOpenDist[probe] or 0)
                                probe = probe + stepDir
                            end
                            local gain = bestBeyond - curOpenDist
                            if gain > 130 then
                                reachBonus = math.min(gain * (isAggro and 0.35 or 0.25), isAggro and 180 or 120)
                            end
                        end

                        -- Штраф за резкий реверс руля против сильной боковой скорости (предотвращает L1->L3 при latV=-15)
                        local targetX = getLaneX(laneSide, l1)
                        local reversingLat = math.abs(latVelX) > 6.5 and ((targetX - x) * latVelX < -1.0)
                        local revPenalty = reversingLat and (math.abs(latVelX) * 18) or 0
                        local finalScore = score + decelKeepBonus + reachBonus - changePenalty - revPenalty
                        if finalScore > bestScore then
                            bestScore = finalScore
                            bestPlan = {
                                lane1 = l1,
                                decel = decel,
                                score = finalScore,
                                isEscape = false,
                                hitT = 99,
                                created = now,
                                laneChangedAt = (activePlan and activePlan.lane1 == l1) and (activePlan.laneChangedAt or now) or now,
                                decelChangedAt = (activePlan and activePlan.decel == decel) and (activePlan.decelChangedAt or now) or now,
                            }
                        end
                    end
                end
            end
        end

        if foundSafeInTier then
            break
        end
    end

    if not bestPlan then
        local bestEscapeLane = clampedCur
        local bestEscapeVal = -1e9
        local bestEscapeHitT = 0
        local laneW = RoadConfig.LANE_WIDTH * 0.6

        local escMin = math.min(maxUsableLane, math.max(1, clampedCur - 1))
        local escMax = math.min(maxUsableLane, clampedCur + 1)
        for l1 = escMin, escMax do
            local _, _, hitT = simulateTrajectory(s, x, mySpeed, speedMph, latVelX, l1, DECEL_FULL, isAggro, 0)
            local lx = getLaneX(laneSide, l1)
            local frontD = 900
            local sideBlocked = false

            for i = 1, recordCount do
                local car = records[i]
                if car and type(car.lateral) == "number" and type(car.dist) == "number"
                    and math.abs(car.lateral - lx) < laneW then
                    local ds = Road.deltaS(s, car.dist) * travelDir
                    if ds >= -10 then frontD = math.min(frontD, ds) end
                    if ds >= -22 and ds <= 55 then sideBlocked = true end
                end
            end

            local val = hitT * 1000 + frontD
            if l1 ~= curLane then
                if sideBlocked then
                    val = val - 600
                else
                    val = val + 260
                end
            end
            if activePlan and activePlan.lane1 == l1 and hitT > 0.25 and not sideBlocked then
                val = val + (laneAge < laneCommitSec and 420 or 240)
            end
            -- В аварийном режиме штрафуем реверс только при реально сильной боковой инерции (>10)
            if math.abs(latVelX) > 10.0 and ((lx - x) * latVelX < -1.0) then
                val = val - (220 + math.abs(latVelX) * 18)
            end
            if val > bestEscapeVal then
                bestEscapeVal = val
                bestEscapeLane = l1
                bestEscapeHitT = hitT
            end
        end
        bestPlan = {
            lane1 = bestEscapeLane,
            decel = DECEL_FULL,
            score = bestEscapeVal,
            isEscape = true,
            hitT = bestEscapeHitT,
            created = now,
            laneChangedAt = (activePlan and activePlan.lane1 == bestEscapeLane) and (activePlan.laneChangedAt or now) or now,
            decelChangedAt = (activePlan and activePlan.decel == DECEL_FULL) and (activePlan.decelChangedAt or now) or now,
        }
    end

    return bestPlan
end

local function updateForecasts(now, tMs, curStep, x, mySpeed, latVel, edgeGap, planChangedNow)
    local i = 1
    while i <= #pendingForecasts do
        local fc = pendingForecasts[i]
        if planChangedNow and fc.step0 ~= curStep then
            if not fc.done03 then fc.changed03 = true end
            fc.changed06 = true
        end

        local elapsed = now - fc.t0
        if not fc.done03 and elapsed >= 0.3 then
            fc.done03 = true
            fc.act03 = {x = x, v = mySpeed, latV = latVel, gap = edgeGap}
        end

        if elapsed >= 0.6 then
            local a3 = fc.act03 or {x = x, v = mySpeed, latV = latVel, gap = edgeGap}
            local line = string.format(
                "FC t0=%dms step0=%d t=%dms step=%d %d->%d(d=%d tb=%.2f/%.2f %s) | 0.3s: x=%.1f/%.1f v=%.0f/%.0f chg=%s | 0.6s: x=%.1f/%.1f v=%.0f/%.0f gap=%+.1f chg=%s",
                fc.t0Ms, fc.step0, tMs, curStep, fc.curLane0, fc.tgtLane, fc.decel, fc.thr0 or 0, fc.brk0 or 0, fc.reason,
                fc.pred03x, a3.x, fc.pred03v, a3.v, fc.changed03 and "Y" or "N",
                fc.pred06x, x, fc.pred06v, mySpeed, edgeGap, fc.changed06 and "Y" or "N"
            )
            pushDiag(line)
            table.remove(pendingForecasts, i)
        else
            i = i + 1
        end
    end
end

pilot = function(dt)
    if not farming then return nil end
    local root = State.chassis
    if not State.active or State.inputBlocked or not root or not root.Parent or root.Anchored then
        return 0, 0, 0
    end

    attachTouchListener(root)
    stepId = stepId + 1
    local now = os.clock()
    local tMs = math.floor((now - startClock) * 1000)

    local s, x = Road.nearestS(root.Position, lastS or State.roadDist)
    lastS = s
    local speedMph = math.abs(tonumber(State.speedMph) or 0)

    local roadFrame = Road.frameAt(s)
    if not laneSide then
        laneSide = x >= 0 and 1 or -1
        travelDir = root.CFrame.LookVector:Dot(roadFrame.LookVector) >= 0 and 1 or -1
    end

    local forwardVec = roadFrame.LookVector * travelDir
    local mySpeed = math.max(0, root.AssemblyLinearVelocity:Dot(forwardVec))
    local latVelX = root.AssemblyLinearVelocity:Dot(roadFrame.RightVector)
    local latVel = latVelX * travelDir

    local rawMaxLane = getSafeMaxLaneAhead(s, mySpeed, 0)
    if rawMaxLane < detectedMaxLane then
        detectedMaxLane = rawMaxLane
        narrowingHoldUntil = now + 1.5
    elseif rawMaxLane > detectedMaxLane then
        if now >= narrowingHoldUntil and getSafeMaxLaneAhead(s, mySpeed, 260) >= rawMaxLane then
            detectedMaxLane = rawMaxLane
        end
    end
    local maxUsableLane = detectedMaxLane
    local edgeGap = calcEdgeGap(laneSide, x, maxUsableLane)

    local curLane = 1
    local bestDist = math.huge
    for i = 1, SHOULDER_LANE do
        local d = math.abs(getLaneX(laneSide, i) - x)
        if d < bestDist then
            bestDist = d
            curLane = i
        end
    end

    if curLane == SHOULDER_LANE then
        if not shoulderEnteredAt then
            shoulderEnteredAt = now
        end
    elseif shoulderEnteredAt then
        shoulderEnteredAt = nil
        shoulderCooldownUntil = now + 3.0
    end

    local shoulderRayNow = (shoulderEnabled and aggressive and maxUsableLane == RoadConfig.LANES_PER_SIDE) and checkShoulderClearByRaycast(s, laneSide, mySpeed, now) or false
    local shoulderAllowedNow = shoulderEnabled and aggressive and (maxUsableLane == RoadConfig.LANES_PER_SIDE) and shoulderRayNow and (speedMph <= 165)

    local throttle, brake, steer, targetLane, planDecel = 0, 0, 0, math.clamp(curLane, 1, maxUsableLane), 0
    local planChangedNow = false

    if not trafficValid then
        targetLane = math.clamp(curLane, 1, maxUsableLane)
        planDecel = -1
        local targetX = Road.laneOffset(laneSide, targetLane)
        local point = Road.pointAt(s + travelDir * math.clamp(mySpeed * 0.65, 38, 220), targetX)
        local localPoint = root.CFrame:PointToObjectSpace(point)
        steer = math.clamp(math.atan2(localPoint.X, -localPoint.Z) / 0.44, -0.4, 0.4)
        throttle, brake = 0, 0.5
    else
        local replanInterval = aggressive and 0.10 or 0.12
        local replanReason = nil
        local oldPlan = activePlan
        local oldEvalScore = 0
        local unsafeInfo = ""

        if not activePlan then
            replanReason = "init"
        elseif activePlan.lane1 > (shoulderAllowedNow and SHOULDER_LANE or maxUsableLane) then
            replanReason = "lane_closed"
        else
            local stillSafe, curScore, hitT, hitId = simulateTrajectory(s, x, mySpeed, speedMph, latVelX, activePlan.lane1, activePlan.decel, aggressive, 0)
            oldEvalScore = curScore
            if not stillSafe then
                if activePlan.isEscape then
                    local prevHitT = activePlan.hitT or 0
                    if hitT < 0.35 and hitT < prevHitT - 0.12 then
                        replanReason = "escape_worse"
                        unsafeInfo = string.format(" hitId=%d hitT=%.2f", hitId or -1, hitT or 0)
                    elseif (now - planAt > replanInterval) then
                        replanReason = "interval"
                        unsafeInfo = string.format(" hitId=%d hitT=%.2f", hitId or -1, hitT or 0)
                    end
                else
                    replanReason = "unsafe"
                    unsafeInfo = string.format(" hitId=%d hitT=%.2f", hitId or -1, hitT or 0)
                    laneCooldownUntil[activePlan.lane1] = now + 0.35
                end
            elseif (now - planAt > replanInterval) then
                replanReason = "interval"
            end
        end

        if replanReason then
            local newPlan = buildBestPlan(s, x, mySpeed, speedMph, latVelX, curLane, maxUsableLane, aggressive, now)
            activePlan = newPlan
            planAt = now

            local changed = (not oldPlan) or (newPlan.lane1 ~= oldPlan.lane1) or (newPlan.decel ~= oldPlan.decel)
            if changed then
                planChangedNow = true
                local oldStr = oldPlan and string.format("L%d(d=%d sc=%.0f)", oldPlan.lane1, oldPlan.decel, oldEvalScore) or "none"
                local newStr = string.format("L%d(d=%d sc=%.0f)", newPlan.lane1, newPlan.decel, newPlan.score or 0)
                pushDiag(string.format("PLAN t=%dms step=%d reason=%s%s | %s -> %s | cur=L%d max=%d gap=%+.1f v=%.0f latV=%+.1f",
                    tMs, stepId, replanReason, unsafeInfo, oldStr, newStr, curLane, maxUsableLane, edgeGap, mySpeed, latVel))

                if #pendingForecasts < 6 then
                    local p3x, p3v = predictStateAt(x, mySpeed, speedMph, latVelX, newPlan.lane1, newPlan.decel, aggressive, 0.3)
                    local p6x, p6v = predictStateAt(x, mySpeed, speedMph, latVelX, newPlan.lane1, newPlan.decel, aggressive, 0.6)
                    local thr0, brk0 = decelToControls(newPlan.decel, State.inStartArea and math.min(targetMph, 45) or targetMph, speedMph)
                    pendingForecasts[#pendingForecasts + 1] = {
                        t0 = now,
                        t0Ms = tMs,
                        step0 = stepId,
                        reason = replanReason,
                        curLane0 = curLane,
                        tgtLane = newPlan.lane1,
                        decel = newPlan.decel,
                        thr0 = thr0,
                        brk0 = brk0,
                        pred03x = p3x,
                        pred03v = p3v,
                        pred06x = p6x,
                        pred06v = p6v,
                        done03 = false,
                        changed03 = false,
                        changed06 = false
                    }
                end
            end
        end

        local maxTargetLane = shoulderAllowedNow and SHOULDER_LANE or maxUsableLane
        targetLane = math.clamp(activePlan.lane1, 1, maxTargetLane)
        planDecel = activePlan.decel
        local targetX = getLaneX(laneSide, targetLane)

        local lateralErr = math.abs(targetX - x)
        local changeBlend = math.clamp((lateralErr - 1.5) / 4.5, 0, 1)

        local cruiseAhead = math.clamp(mySpeed * 0.66, 38, 220)
        local changeAhead = math.clamp(mySpeed * (aggressive and 0.38 or 0.42), 28, aggressive and 120 or 135)
        local aheadDist = cruiseAhead + (changeAhead - cruiseAhead) * changeBlend

        local point = Road.pointAt(s + travelDir * aheadDist, targetX)
        local localPoint = root.CFrame:PointToObjectSpace(point)
        local targetDiv = aggressive and 0.34 or 0.37
        local steerDiv = 0.44 + (targetDiv - 0.44) * changeBlend
        local rawSteer = math.atan2(localPoint.X, -localPoint.Z) / steerDiv

        local maxSteer = getMaxSteerForSpeed(speedMph)
        local latBoost = 0
        if changeBlend > 0 then
            local signedErr = (targetX - x) * travelDir
            local desiredLatV = math.clamp(signedErr * 2.0, -12, 12)
            latBoost = math.clamp((desiredLatV - latVel) * 0.014, -0.18, 0.18) * changeBlend * (0.5 + 0.5 * maxSteer)
        end

        local damp = (aggressive and 0.014 or 0.016) * (1 - 0.55 * changeBlend)
        local overLatDamp = 0
        local maxSafeLatV = aggressive and 18.5 or 14.0
        if math.abs(latVel) > maxSafeLatV then
            local excess = math.abs(latVel) - maxSafeLatV
            overLatDamp = (latVel > 0 and 1 or -1) * math.min(excess * 0.045, 0.45)
        end
        local targetSteer = math.clamp(rawSteer + latBoost - latVel * damp - overLatDamp, -maxSteer, maxSteer)

        -- Плавное ограничение скорости поворота руля (убирает резкие рывки за 1 кадр)
        local isEmergency = activePlan and (activePlan.decel >= DECEL_FULL or activePlan.isEscape)
        local isUrgent = activePlan and (activePlan.decel >= DECEL_HARD)
        local reversingSteer = (targetSteer * prevSteer < -0.02) or (lateralErr > 3.0)
        local ratePerSec = isEmergency and 16.0 or ((isUrgent or reversingSteer) and 10.5 or 3.8)
        local maxSteerRate = ratePerSec * math.clamp(dt or 0.016, 0.005, 0.05)
        steer = prevSteer + math.clamp(targetSteer - prevSteer, -maxSteerRate, maxSteerRate)
        steer = math.clamp(steer, -maxSteer, maxSteer)
        prevSteer = steer

        local desired = targetMph
        if State.inStartArea then
            desired = math.min(desired, 45)
        end

        throttle, brake = decelToControls(activePlan.decel, desired, speedMph)

        -- Контролируемый замер торможения на прямой (кнопка "Brake cal")
        if calEnabled and not State.inStartArea then
            local stepCfg = CAL_STEPS[calIdx]
            if stepCfg then
                local laneCenterX = Road.laneOffset(laneSide, curLane)
                local aheadInLane = 999
                local laneW = RoadConfig.LANE_WIDTH * 0.6
                for i = 1, recordCount do
                    local car = records[i]
                    if car and type(car.lateral) == "number" and type(car.dist) == "number"
                        and math.abs(car.lateral - laneCenterX) < laneW then
                        local ds = Road.deltaS(s, car.dist) * travelDir
                        if ds >= 0 then aheadInLane = math.min(aheadInLane, ds) end
                    end
                end

                if not calState then
                    local ready = (speedMph >= math.max(55, targetMph - 8))
                        and (math.abs(laneCenterX - x) < 2.0)
                        and (curLane <= maxUsableLane)
                        and (aheadInLane > 380)
                        and (activePlan.decel == DECEL_GAS)
                    if ready then
                        calState = {
                            lane = curLane,
                            t0 = now,
                            v0 = mySpeed,
                            mph0 = speedMph,
                            lastSampleT = now,
                            lastV = mySpeed,
                            v03 = nil,
                            t03 = nil,
                            v06 = nil,
                            t06 = nil,
                        }
                        pushDiag(string.format("CAL_START lvl=%s targetMph=%d v0=%.1f mph0=%.1f brk=%.2f lane=L%d ahead=%.0f",
                            stepCfg.name, targetMph, mySpeed, speedMph, stepCfg.brk, curLane, aheadInLane))
                    end
                end

                if calState then
                    local elapsed = now - calState.t0
                    local abort = (aheadInLane < 140) or (calState.lane > maxUsableLane) or (speedMph < 22)
                    if abort then
                        pushDiag(string.format("CAL_ABORT lvl=%s dt=%.2fs ahead=%.0f v=%.1f",
                            stepCfg.name, elapsed, aheadInLane, mySpeed))
                        calState = nil
                    else
                        -- Держим полосу и подаём чистую команду тормоза
                        targetLane = calState.lane
                        local calX = Road.laneOffset(laneSide, calState.lane)
                        local calPt = Road.pointAt(s + travelDir * math.clamp(mySpeed * 0.66, 38, 220), calX)
                        local calLocal = root.CFrame:PointToObjectSpace(calPt)
                        steer = math.clamp(math.atan2(calLocal.X, -calLocal.Z) / 0.44 - latVel * 0.014, -maxSteer, maxSteer)
                        throttle, brake = 0, stepCfg.brk

                        if not calState.v03 and elapsed >= 0.30 then
                            calState.v03 = mySpeed
                            calState.t03 = elapsed
                        end
                        if not calState.v06 and elapsed >= 0.60 then
                            calState.v06 = mySpeed
                            calState.t06 = elapsed
                        end
                        if now - calState.lastSampleT >= 0.10 then
                            local segDt = now - calState.lastSampleT
                            local instDecel = segDt > 0 and ((calState.lastV - mySpeed) / segDt) or 0
                            pushDiag(string.format("CAL_TICK lvl=%s dt=%.2fs v=%.1f mph=%.1f thr=%.2f brk=%.2f instDec=%.1f",
                                stepCfg.name, elapsed, mySpeed, speedMph, throttle, brake, instDecel))
                            calState.lastSampleT = now
                            calState.lastV = mySpeed
                        end

                        if elapsed >= 0.85 then
                            local avgDec = elapsed > 0 and ((calState.v0 - mySpeed) / elapsed) or 0
                            local d03 = (calState.v03 and calState.t03 and calState.t03 > 0) and ((calState.v0 - calState.v03) / calState.t03) or 0
                            local d06 = (calState.v06 and calState.t06 and calState.t06 > 0) and ((calState.v0 - calState.v06) / calState.t06) or 0
                            pushDiag(string.format("CAL_SUM lvl=%s mph0=%.0f v0=%.1f vEnd=%.1f dt=%.2fs avgDec=%.1f d03=%.1f d06=%.1f brk=%.2f",
                                stepCfg.name, calState.mph0, calState.v0, mySpeed, elapsed, avgDec, d03, d06, stepCfg.brk))
                            calState = nil
                            calIdx = calIdx + 1
                            if calIdx > #CAL_STEPS then
                                calEnabled = false
                                calIdx = 1
                                note = "Brake cal done! Check diag log."
                            else
                                note = "Brake cal: next " .. CAL_STEPS[calIdx].name
                            end
                        end
                    end
                end
            end
        end
    end

    lastControl.throttle = throttle
    lastControl.brake = brake
    lastControl.steer = steer
    lastControl.curLane = curLane
    lastControl.targetLane = targetLane
    lastControl.latVel = latVel
    lastControl.latVelX = latVelX
    lastControl.x = x
    lastControl.mySpeed = mySpeed
    lastControl.decel = planDecel
    lastControl.trafficOk = trafficValid
    lastControl.edgeGap = edgeGap

    updateForecasts(now, tMs, stepId, x, mySpeed, latVel, edgeGap, planChangedNow)

    if trafficValid and lastTrackedTargetLane and targetLane ~= lastTrackedTargetLane then
        laneSwitchTimes[#laneSwitchTimes + 1] = now
        while #laneSwitchTimes > 0 and now - laneSwitchTimes[1] > 1.5 do
            table.remove(laneSwitchTimes, 1)
        end
        if #laneSwitchTimes >= 3 then
            logPerf("LANE_OSCILLATION", "Switched target lane 3+ times in 1.5s", s, x, speedMph, mySpeed, latVelX, planDecel)
            laneSwitchTimes = {}
        end
    end
    if trafficValid then
        lastTrackedTargetLane = targetLane
    end

    if not trafficValid and speedMph > 40 and not State.inStartArea then
        logPerf("TRAFFIC_DATA_LOST", "Traffic unavailable, applying fallback brake", s, x, speedMph, mySpeed, latVelX, 0)
    elseif trafficValid and planDecel >= DECEL_LIGHT and speedMph > 60 and not State.inStartArea then
        logPerf("FORCED_BRAKE", "Planner forced decel=" .. tostring(planDecel), s, x, speedMph, mySpeed, latVelX, planDecel)
    end

    recordTelemetry(s, x, speedMph, tMs, stepId)

    return throttle, brake, steer
end

local function ensureCar()
    if os.clock() - spawnAt < 12 then return end
    spawnAt = os.clock()
    local api = Front._test
    if type(api) ~= "table" or type(api.info) ~= "function" then
        note = "Select a car and press Drive once."
        return
    end
    local info = api.info()
    if info.busy then return end
    local owned = {}
    for token in tostring(info.cars or ""):gmatch("[^,]+") do
        if not token:find("$", 1, true) then owned[#owned + 1] = token:gsub("%*", "") end
    end
    local pick
    for _, id in ipairs(owned) do
        if not pick or id == info.pick or id == info.last then pick = id end
    end
    if info.mode == "hub" or info.mode == "picker" then
        if pick then Front.driveCar(pick)
        elseif info.mode == "hub" then api.play()
        else note = "Choose your free starter car once." end
    elseif info.mode == "driving" or info.mode == "legacy" then
        api.respawn()
    else
        note = "Waiting for the game menu: " .. tostring(info.mode)
    end
end

local farmButton = button("Auto farm: ON", 0, function() toggleFarm(not farming) end)
local boostButton = button("Score boost: ON", 1, function() boost = not boost end)
local dailyButton = button("Daily reward: AUTO", 2, function() autoDaily = not autoDaily end)
local speedButton = button("Cruise speed: 240 mph", 3, function()
    speedIndex = (speedIndex % #speedSteps) + 1
    targetMph = speedSteps[speedIndex]
end)
button("Bank current streak", 4, function() heat.over("garage") end)
button("Recover to road", 5, function()
    note = recover() and "Road reset requested." or "Road reset unavailable."
end)
button("Claim daily now", 6, function() Daily.claimToday() end)
local modeButton = button("Drive mode: NORMAL", 7, function()
    aggressive = not aggressive
    activePlan = nil
end)
local logButton = button("Copy crash log (0)", 8, function()
    if #crashHistory == 0 then
        note = "No crashes logged yet."
        return
    end
    local all = table.concat(crashHistory, "\n")
    if type(setclipboard) == "function" then
        setclipboard(all)
        note = "Crash log copied to clipboard."
    else
        note = "Saved to " .. LOG_FILE .. " (no clipboard)."
    end
end)
local perfButton = button("Copy perf log (0)", 9, function()
    if #perfHistory == 0 then
        note = "No perf issues logged yet."
        return
    end
    local all = table.concat(perfHistory, "\n")
    if type(setclipboard) == "function" then
        setclipboard(all)
        note = "Perf log copied to clipboard."
    else
        note = "Saved to " .. PERF_FILE .. " (no clipboard)."
    end
end)
local diagButton = button("Copy diag log (0)", 10, function()
    if #diagHistory == 0 then
        note = "No diag entries yet."
        return
    end
    local all = table.concat(diagHistory, "\n")
    if type(setclipboard) == "function" then
        setclipboard(all)
        note = "Diag log copied to clipboard."
    else
        note = "Saved to " .. DIAG_FILE .. " (no clipboard)."
    end
end)
local worldVolButton = button("World/Engine vol: 50%", 11, function()
    worldVolIdx = (worldVolIdx % #worldSteps) + 1
    local mult = worldSteps[worldVolIdx]
    if racerOut and racerOut.Parent then
        racerOut.Volume = math.clamp(baseRacerVol * mult, 0, 3)
    end
    if worldGroup and worldGroup.Parent then
        worldGroup.Volume = math.clamp(baseWorldVol * mult, 0, 10)
    end
end)
local musicVolButton = button("Music vol: 100%", 12, function()
    musicVolIdx = (musicVolIdx % #musicSteps) + 1
    local mult = musicSteps[musicVolIdx]
    if musicGroup and musicGroup.Parent then
        musicGroup.Volume = math.clamp(baseMusicVol * mult, 0, 10)
    end
end)
local calButton = button("Brake cal: OFF", 13, function()
    calEnabled = not calEnabled
    calIdx = 1
    calState = nil
    note = calEnabled and "Brake cal armed (needs clear lane)" or "Brake cal cancelled."
end)
local shoulderButton = button("Shoulder pass: OFF", 14, function()
    shoulderEnabled = not shoulderEnabled
    activePlan = nil
end)

applyAudio()
toggleFarm(true)
farmButton.BackgroundColor3 = Color3.fromRGB(28, 94, 80)

local close = make("TextButton", {Text = "x", Size = UDim2.fromOffset(32, 32),
    Position = UDim2.new(1, -38, 0, 5), BackgroundTransparency = 1,
    TextColor3 = Color3.fromRGB(225, 232, 245), TextSize = 20}, panel)

local function stop()
    if not alive then return end
    toggleFarm(false)
    alive = false
    pcall(function() RunService:UnbindFromRenderStep("LunyxAudioOverride") end)
    if racerOut and racerOut.Parent then racerOut.Volume = baseRacerVol end
    if worldGroup and worldGroup.Parent then worldGroup.Volume = baseWorldVol end
    if musicGroup and musicGroup.Parent then musicGroup.Volume = baseMusicVol end
    if touchConn then
        touchConn:Disconnect()
        touchConn = nil
    end
    for _, connection in ipairs(links) do connection:Disconnect() end
    gui:Destroy()
end
env.LunyxDriveStop = stop
connect(close.Activated, stop)
connect(UIS.InputBegan, function(input, processed)
    if processed then return end
    if input.KeyCode == Enum.KeyCode.RightControl then panel.Visible = not panel.Visible end
    if farming and (input.KeyCode == Enum.KeyCode.S or input.KeyCode == Enum.KeyCode.Space) then
        toggleFarm(false)
    end
end)

local dragAt, panelAt
connect(title.InputBegan, function(input)
    if input.UserInputType == Enum.UserInputType.MouseButton1 then
        dragAt, panelAt = input.Position, panel.Position
    end
end)
connect(UIS.InputEnded, function(input)
    if input.UserInputType == Enum.UserInputType.MouseButton1 then dragAt = nil end
end)
connect(UIS.InputChanged, function(input)
    if dragAt and input.UserInputType == Enum.UserInputType.MouseMovement then
        local delta = input.Position - dragAt
        panel.Position = panelAt + UDim2.fromOffset(delta.X, delta.Y)
    end
end)

local function step(dt)
    if not alive then return end
    local now = os.clock()
    if farming then
        Controls.autopilot = pilot
        if not State.active then
            ensureCar()
        elseif State.chassis and State.chassis.Parent then
            local speed = math.abs(tonumber(State.speedMph) or 0)

            if not State.inputBlocked then
                local curS = lastS or State.roadDist or 0
                local ok, err = pcall(updateTraffic, curS)
                if not ok then
                    recordCount = 0
                    trafficValid = false
                    warn("[Lunyx traffic] " .. tostring(err))
                end
            end

            if not State.inputBlocked and now - recoverAt > 3 then
                if (lastSpeedMph - speed) >= 28 and lastSpeedMph > 35 then
                    logCrash("SUDDEN_IMPACT", lastSpeedMph, speed)
                elseif State.overturned and lastSpeedMph > 25 then
                    logCrash("OVERTURNED", lastSpeedMph, speed)
                end

                local isHoldingBack = (lastControl.decel > 0) or (not lastControl.trafficOk) or lastControl.throttle < 0.85
                if not State.inStartArea and isHoldingBack and speed > 15 and speed < targetMph - 35 then
                    slowTimer = slowTimer + dt
                    if slowTimer >= 2.5 then
                        slowTimer = 0
                        logPerf("SLOW_PACE", "Stuck below target speed for 2.5s",
                            lastS or State.roadDist or 0, lastControl.x, speed, lastControl.mySpeed, lastControl.latVelX, lastControl.decel)
                    end
                else
                    slowTimer = 0
                end
            end
            lastSpeedMph = speed

            stuck = speed < 3 and not State.inputBlocked and stuck + dt or 0
            if (stuck > 12 or State.overturned) and now - recoverAt > 10 then recover() end
            if not note:find("Crash #", 1, true) then
                note = State.inputBlocked and "Waiting for menu to close..." or "Auto driving"
            end
        end
    end

    tickAt = tickAt + dt
    if tickAt >= 0.2 then
        local elapsed = math.min(tickAt, 0.25)
        tickAt = 0
        if farming and State.active and State.chassis and not State.inputBlocked then
            if boost and not State.inStartArea and ServerRules.earnRate() > 0
                and math.abs(tonumber(State.speedMph) or 0) >= Rules.STREAK_SLOW_MPH then
                local rawPerSecond = math.min(1500, (Rules.MAX_RAW_PER_SEC or 6000) * 0.25)
                heat.add(rawPerSecond * elapsed, nil, true, false, false)
            end
        end
    end

    if autoDaily and now - dailyAt > 30 then
        dailyAt = now
        if player:GetAttribute("DailyClaimable") == true then Daily.claimToday() end
    end

    uiAt = uiAt + dt
    if uiAt >= 0.5 then
        uiAt = 0
        local confirmed = tonumber(heat.profile.credits) or 0
        if confirmed ~= observedCredits then observedCredits, lastConfirmedAt = confirmed, now end
        local rate = farming and (confirmed - farmBaseline) * 60 / math.max(now - farmStarted, 1) or 0
        local pending = math.max(0, (heat.balance()) - confirmed)
        local warning = farming and boost and pending > 100 and now - lastConfirmedAt > 20
        status.Text = string.format("Server cash: $%d  (+%d)\nPending: $%d | $%d/min\nSpeed: %d mph | Traffic: %d%%\n%s",
            confirmed, confirmed - baseline, pending, math.floor(rate),
            math.abs(tonumber(State.speedMph) or 0), math.round(ServerRules.traffic() * 100),
            warning and "No server payment yet; boost unconfirmed." or note)
        farmButton.Text = "Auto farm: " .. (farming and "ON" or "OFF")
        farmButton.BackgroundColor3 = farming and Color3.fromRGB(28, 94, 80) or Color3.fromRGB(39, 46, 60)
        boostButton.Text = "Score boost: " .. (boost and "ON" or "OFF")
        dailyButton.Text = "Daily reward: " .. (autoDaily and "AUTO" or "OFF")
        speedButton.Text = "Cruise speed: " .. targetMph .. " mph"
        modeButton.Text = "Drive mode: " .. (aggressive and "AGGRESSIVE" or "NORMAL")
        logButton.Text = "Copy crash log (" .. crashCount .. ")"
        perfButton.Text = "Copy perf log (" .. perfCount .. ")"
        diagButton.Text = "Copy diag log (" .. diagCount .. ")"
        worldVolButton.Text = "World/Engine vol: " .. math.round(worldSteps[worldVolIdx] * 100) .. "%"
        musicVolButton.Text = "Music vol: " .. math.round(musicSteps[musicVolIdx] * 100) .. "%"
        calButton.Text = calEnabled and ("Brake cal: " .. (CAL_STEPS[calIdx] and CAL_STEPS[calIdx].name or "ON")) or "Brake cal: OFF"
        calButton.BackgroundColor3 = calEnabled and Color3.fromRGB(120, 82, 28) or Color3.fromRGB(39, 46, 60)
        shoulderButton.Text = "Shoulder pass: " .. (shoulderEnabled and "ON" or "OFF")
    end
end

connect(RunService.Heartbeat, function(dt)
    local ok, err = pcall(step, dt)
    if not ok then
        if farming then toggleFarm(false) end
        note = "Error: " .. tostring(err)
        status.Text = note
        warn("[Lunyx] " .. note)
    end
end)
