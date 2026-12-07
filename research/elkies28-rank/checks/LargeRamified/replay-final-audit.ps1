# Source-only final audit replay.  Raw compiler logs stay in ignored replay paths.
$ErrorActionPreference = "Stop"
$here = $PSScriptRoot
& (Join-Path $here "replay-independence.ps1") `
    -Target K28FinalAudit `
    -VerificationDirectory final-audit-cft25 `
    -Jobs 2
exit $LASTEXITCODE
