[CmdletBinding()]
param(
    [switch]$Replay,
    [ValidateRange(0, 16)][int]$Columns = 0
)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path -LiteralPath "$PSScriptRoot\..\..\..\..").Path
$lake = 'C:\Users\centa\.elan\bin\lake.exe'
$python = 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe'
foreach ($tool in @($lake, $python)) {
    if (-not (Test-Path -LiteralPath $tool -PathType Leaf)) { throw "Pinned executable unavailable: $tool" }
}
Push-Location -LiteralPath $repo
try {
& $lake build K28PrimitiveIntSupport
if ($LASTEXITCODE -ne 0) { throw "LAKE_BUILD_RC=$LASTEXITCODE" }
foreach ($module in @('SmallTests', 'RealProbes', 'AuditTemplate', 'NorthStar', 'AugmentedRelation')) {
    & $lake env lean "$PSScriptRoot\$module.lean"
    if ($LASTEXITCODE -ne 0) { throw "TEST_RC=$LASTEXITCODE MODULE=$module" }
}
if ($Replay) {
    & $python -B "$PSScriptRoot\ReplayFeasibility.py" --columns $Columns
    if ($LASTEXITCODE -ne 0) { throw "REPLAY_RC=$LASTEXITCODE" }
}
'BOUNDED_COMPONENT_VERIFIED=no native_decide, no all-column claim'
} finally {
    Pop-Location
}
