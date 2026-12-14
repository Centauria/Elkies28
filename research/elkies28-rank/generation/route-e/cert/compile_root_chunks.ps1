param(
    [int]$From = 1,
    [int]$To = 445,
    [int]$Concurrency = 6,
    [int]$LeanThreads = 2,
    [string]$OutDir = ".lake/build/lib/lean/RouteE/Cert",
    [string]$LogDir = "research/elkies28-rank/generation/route-e/cert/scratch/buildlogs_root",
    [switch]$SkipExisting
)
$ErrorActionPreference = "Stop"
New-Item -ItemType Directory -Force -Path $OutDir | Out-Null
New-Item -ItemType Directory -Force -Path $LogDir | Out-Null
$env:LEAN_NUM_THREADS = "$LeanThreads"
$files = @()
for ($i = $From; $i -le $To; $i++) {
    $src = "proof/RouteE/Cert/Cover{0:d3}.lean" -f $i
    $o = Join-Path $OutDir ("Cover{0:d3}.olean" -f $i)
    if ($SkipExisting -and (Test-Path $o)) {
        $oi = Get-Item $o
        if ($oi.Length -gt 1MB -and $oi.LastWriteTime -ge (Get-Item $src).LastWriteTime) { continue }
    }
    $files += $src
}
Write-Output ("DRIVER start files={0} range={1}..{2} concurrency={3} threads={4}" -f $files.Count, $From, $To, $Concurrency, $LeanThreads)
$sw = [System.Diagnostics.Stopwatch]::StartNew()
$queue = [System.Collections.Queue]::new()
$files | ForEach-Object { $queue.Enqueue($_) }
$running = @()
$done = 0
$failed = @()
$total = $files.Count
function Start-One($f) {
    $base = [System.IO.Path]::GetFileNameWithoutExtension($f)
    $log = Join-Path $LogDir "$base.log"
    $o = Join-Path $OutDir "$base.olean"
    $p = Start-Process -FilePath "lake" -ArgumentList @("env", "lean", $f, "-o", $o) -NoNewWindow -PassThru -RedirectStandardOutput $log -RedirectStandardError "$log.err"
    return @{ File = $f; Base = $base; Proc = $p; Log = $log; T0 = [System.Diagnostics.Stopwatch]::StartNew() }
}
while ($queue.Count -gt 0 -or $running.Count -gt 0) {
    while ($running.Count -lt $Concurrency -and $queue.Count -gt 0) {
        $running += Start-One ($queue.Dequeue())
    }
    $still = @()
    foreach ($r in $running) {
        if ($r.Proc.HasExited) {
            $r.T0.Stop()
            $r.Proc.WaitForExit()
            $code = $r.Proc.ExitCode
            $sec = [math]::Round($r.T0.Elapsed.TotalSeconds, 2)
            $done++
            if ($code -ne 0) { $failed += $r.File }
            $msg = "[{0}/{1}] {2} exit={3} {4}s elapsed={5}s" -f $done, $total, $r.Base, $code, $sec, [math]::Round($sw.Elapsed.TotalSeconds, 1)
            Write-Output $msg
        } else {
            $still += $r
        }
    }
    $running = $still
    if ($running.Count -gt 0) { Start-Sleep -Milliseconds 150 }
}
$sw.Stop()
Write-Output ("DRIVER done files={0} failed={1} wall={2}s" -f $total, $failed.Count, [math]::Round($sw.Elapsed.TotalSeconds, 2))
if ($failed.Count -gt 0) { Write-Output ("FAILED: " + ($failed -join " ")) }
