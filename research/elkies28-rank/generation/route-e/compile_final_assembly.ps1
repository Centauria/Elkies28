# Compile proof/RouteE/FinalAssembly.lean against the kernel-built non-scalar
# aggregate oleans in the read-only line1 repository.
#
# The non-scalar aggregate R000000R133640 is built by the line1 session in
# D:\Spaces\Lean\Elkies28-line1 (proof/NonScalar, 1336 batches plus generated
# aggregates).  Its oleans are imported through LEAN_PATH without copying or
# merging the 5 GB source tree into this repository.
#
# Search-path layout (Lean resolves a module namespace in the FIRST root that
# has its directory, so ordering matters):
#   1. routee_overlay/  : junction to THIS repository's RouteE olean directory
#                         (so RouteE.* loads our freshly built modules);
#   2. line1 build dir  : the full root + NonScalar + OAI environment;
#   3. base (this repo) : Mathlib/packages and the three BDF oleans that only
#                         exist in this repository.
# Every root module imported by proof/RouteE is source-identical between the
# two repositories except K28LargeRamifiedFactorCover (proof-body-only change),
# as recorded by routee_root_compat.py.
#
# Usage (from the repository root):
#   pwsh -File research/elkies28-rank/generation/route-e/compile_final_assembly.ps1
param(
    [string]$Line1Root = 'D:\Spaces\Lean\Elkies28-line1',
    [string]$AggregateOlean = 'NonScalar\GeneratedAggregates\R000000R133640.olean'
)

$ErrorActionPreference = 'Stop'
$root = (Get-Location).Path
$line1Build = Join-Path $Line1Root '.lake\build\lib\lean'
$agg = Join-Path $line1Build $AggregateOlean
if (-not (Test-Path $agg)) {
    Write-Output "MISSING: $agg"
    exit 2
}

$overlay = Join-Path $root 'research\elkies28-rank\generation\route-e\routee_overlay'
New-Item -ItemType Directory -Force -Path $overlay | Out-Null
$routeeOleanDir = Join-Path $root '.lake\build\lib\lean\RouteE'
if (-not (Test-Path (Join-Path $overlay 'RouteE'))) {
    cmd /c mklink /J (Join-Path $overlay 'RouteE') $routeeOleanDir | Out-Null
}

$base = ((& lake env cmd /c echo %LEAN_PATH%) | Out-String).Trim()
if (-not $base) {
    Write-Output 'FAILED to capture LEAN_PATH from lake env'
    exit 3
}
$env:LEAN_PATH = "$overlay;$line1Build;$base"

$logDir = Join-Path $root 'research\elkies28-rank\generation\route-e'
$log = Join-Path $logDir 'compile_final_assembly.log'
$olean = Join-Path $root '.lake\build\lib\lean\RouteE\FinalAssembly.olean'

$sw = [Diagnostics.Stopwatch]::StartNew()
& 'C:\Users\centa\.elan\bin\lean.exe' -o $olean 'proof\RouteE\FinalAssembly.lean' *> $log
$ec = $LASTEXITCODE
$secs = [math]::Round($sw.Elapsed.TotalSeconds)
Write-Output "EXIT=$ec elapsed=${secs}s"
if ($ec -eq 0) {
    Write-Output "OLEAN=$olean"
    Select-String -Path $log -Pattern 'axioms ok|depends on axioms|does not depend|theorem Elkies28\.RouteE' |
        ForEach-Object { $_.Line.Substring(0, [Math]::Min(180, $_.Line.Length)) }
} else {
    Get-Content $log -Tail 25 | ForEach-Object { $_.Substring(0, [Math]::Min(180, $_.Length)) }
}
exit $ec
