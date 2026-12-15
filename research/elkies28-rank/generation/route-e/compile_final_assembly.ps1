# Compile proof/RouteE/FinalAssembly.lean against the kernel-built non-scalar
# aggregate oleans in the read-only line1 repository.
#
# The non-scalar aggregate R000000R133640 is built by the line1 session in
# D:\Spaces\Lean\Elkies28-line1 (proof/NonScalar: 1336 batches, 1336
# BatchIntervals, 149 generated aggregates; ~55 GB of build artifacts).  Its
# oleans are imported through Lake's search path suffix without copying or
# merging the 5 GB source tree into this repository:
#
#   * 314 RawRoot oleans absent from this repository's build dir are copied
#     from line1 once (5.3 GB); every other root module imported by the
#     NonScalar closure is source-identical between the two repositories except
#     RawKummer/RawLocal (import lines only) and K28LargeRamifiedFactorCover
#     (proof body only), so mixing them is statement-compatible;
#   * `lake env` builds LEAN_PATH = <this repo build dir>;...;<inherited
#     LEAN_PATH>, so setting `$env:LEAN_PATH` to the line1 build directory puts
#     line1 LAST.  RouteE.*, K28*, RawRoot and the three BDF modules resolve
#     from this repository, while NonScalar.* (absent here) falls through to
#     line1.
#
# Usage (from the repository root):
#   pwsh -File research/elkies28-rank/generation/route-e/compile_final_assembly.ps1
param(
    [string]$Line1Root = 'D:\Spaces\Lean\Elkies28-line1',
    [string]$AggregateOlean = 'NonScalar\GeneratedAggregates\R000000R133640.olean',
    [int]$MemoryMB = 49152
)

$ErrorActionPreference = 'Stop'
$root = (Get-Location).Path
$line1Build = Join-Path $Line1Root '.lake\build\lib\lean'
$agg = Join-Path $line1Build $AggregateOlean
if (-not (Test-Path $agg)) {
    Write-Output "MISSING: $agg"
    exit 2
}

# Stage the RawRoot oleans that line1's NonScalar closure needs but this
# repository's build does not contain (the sources are identical in both).
$l1Raw = Join-Path $line1Build 'RawRoot'
$l2Raw = Join-Path $root '.lake\build\lib\lean\RawRoot'
New-Item -ItemType Directory -Force -Path $l2Raw | Out-Null
$missing = @(Get-ChildItem $l1Raw -Filter *.olean | Where-Object { -not (Test-Path (Join-Path $l2Raw $_.Name)) })
if ($missing.Count -gt 0) {
    Write-Output "copying $($missing.Count) RawRoot oleans from line1"
    foreach ($f in $missing) { Copy-Item $f.FullName (Join-Path $l2Raw $f.Name) -Force }
}

$env:LEAN_PATH = $line1Build
$logDir = Join-Path $root 'research\elkies28-rank\generation\route-e'
$log = Join-Path $logDir 'compile_final_assembly.log'
$olean = Join-Path $root '.lake\build\lib\lean\RouteE\FinalAssembly.olean'

$sw = [Diagnostics.Stopwatch]::StartNew()
& lake env lean -M $MemoryMB -j 1 -o $olean 'proof\RouteE\FinalAssembly.lean' *> $log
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
