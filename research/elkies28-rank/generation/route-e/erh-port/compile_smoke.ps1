param(
    [string[]]$Modules = @(
        'OAI.NumberTheory.Transcendence.Basic',
        'OAI.NumberTheory.Transcendence.Arith.RingOfIntegers',
        'OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.PrincipalDefs',
        'OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Width',
        'OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta'
    ),
    [string]$ReportName = 'smoke-report.json',
    [switch]$EmitOlean
)

$ErrorActionPreference = 'Stop'
$workspace = (Resolve-Path -LiteralPath '.').Path
$portRoot = (Resolve-Path -LiteralPath 'research/elkies28-rank/generation/route-e/erh-port').Path
$reference = Join-Path $portRoot 'openai-math/lean'
$port = Join-Path $portRoot 'port'
$logs = Join-Path $portRoot 'build-logs'
$env:LEAN_NUM_THREADS = '2'
$env:LEAN_PATH = $port + [System.IO.Path]::PathSeparator + $env:LEAN_PATH
New-Item -ItemType Directory -Path $port, $logs -Force | Out-Null

$results = @()
foreach ($module in $Modules) {
    $relative = ($module -replace '\.', '/') + '.lean'
    $source = Join-Path $reference $relative
    $destination = Join-Path $port $relative
    if (-not (Test-Path -LiteralPath $source -PathType Leaf)) {
        throw "Missing upstream source: $source"
    }
    New-Item -ItemType Directory -Path (Split-Path -Parent $destination) -Force | Out-Null
    if (-not (Test-Path -LiteralPath $destination -PathType Leaf)) {
        Copy-Item -LiteralPath $source -Destination $destination
    }

    $logName = ($module -replace '\.', '_') + '.log'
    $log = Join-Path $logs $logName
    $stopwatch = [System.Diagnostics.Stopwatch]::StartNew()
    $arguments = @()
    if ($EmitOlean) {
        $olean = [System.IO.Path]::ChangeExtension($destination, '.olean')
        $arguments += @('-o', $olean)
    }
    $arguments += $destination
    $output = & lake env lean @arguments 2>&1
    $exitCode = $LASTEXITCODE
    $stopwatch.Stop()
    $output | Out-File -LiteralPath $log -Encoding utf8
    $results += [pscustomobject]@{
        module = $module
        exitCode = $exitCode
        milliseconds = $stopwatch.ElapsedMilliseconds
        sourceSha256 = (Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash.ToLowerInvariant()
        portedSha256 = (Get-FileHash -LiteralPath $destination -Algorithm SHA256).Hash.ToLowerInvariant()
        command = "LEAN_NUM_THREADS=2 LEAN_PATH=$port lake env lean $($arguments -join ' ')"
        log = $log
    }
    Write-Output "$module exit=$exitCode elapsedMs=$($stopwatch.ElapsedMilliseconds)"
    $output | Select-Object -First 30
}

$report = Join-Path $portRoot $ReportName
$results | ConvertTo-Json -Depth 3 | Out-File -LiteralPath $report -Encoding utf8
Write-Output "REPORT=$report"
