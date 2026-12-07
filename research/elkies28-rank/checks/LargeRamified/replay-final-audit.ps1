# Source-only final audit replay.  Raw compiler logs stay in ignored replay paths.
param(
    [string]$DependencyPackage = "D:\Spaces\Lean\F2_rank_LB\materials\Elkies28LinearCertMaterials",
    [int]$Jobs = 2
)
$ErrorActionPreference = "Stop"
$here = $PSScriptRoot
& (Join-Path $here "replay-independence.ps1") `
    -DependencyPackage $DependencyPackage `
    -Target K28FinalAudit `
    -VerificationDirectory final-audit-cft25 `
    -Jobs $Jobs
exit $LASTEXITCODE
