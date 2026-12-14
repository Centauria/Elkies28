param(
    [Parameter(Mandatory = $true)][string]$Modules,
    [int]$Concurrency = 6,
    [int]$LeanThreads = 2,
    [string]$OutRoot = ".lake/build/lib/lean",
    [string]$LogDir = "research/elkies28-rank/generation/route-e/cert/scratch/buildlogs_block",
    [switch]$SkipExisting
)
$ErrorActionPreference = "Stop"
New-Item -ItemType Directory -Force -Path $LogDir | Out-Null
$env:LEAN_NUM_THREADS = "$LeanThreads"
$jobs = @()
foreach ($m in ($Modules -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' })) {
    $rel = $m -replace '\.', '/'
    $src = "proof/$rel.lean"
    $o = Join-Path $OutRoot "$rel.olean"
    if (-not (Test-Path $src)) { throw "missing source $src" }
    $odir = Split-Path -Parent $o
    New-Item -ItemType Directory -Force -Path $odir | Out-Null
    if ($SkipExisting -and (Test-Path $o)) {
        $oi = Get-Item $o
        if ($oi.Length -gt 1000 -and $oi.LastWriteTime -ge (Get-Item $src).LastWriteTime) { continue }
    }
    $jobs += @{ Mod = $m; Src = $src; Out = $o; Base = ($m -replace '\.', '_') }
}
Write-Output ("DRIVER start modules={0} concurrency={1} threads={2}" -f $jobs.Count, $Concurrency, $LeanThreads)
$sw = [System.Diagnostics.Stopwatch]::StartNew()
$queue = [System.Collections.Queue]::new()
$jobs | ForEach-Object { $queue.Enqueue($_) }
$running = @()
$done = 0
$failed = @()
$total = $jobs.Count
function Start-One($j) {
    $log = Join-Path $LogDir "$($j.Base).log"
    $err = Join-Path $LogDir "$($j.Base).err"
    $p = Start-Process -FilePath "lake" -ArgumentList @("env", "lean", $j.Src, "-o", $j.Out) -NoNewWindow -PassThru -RedirectStandardOutput $log -RedirectStandardError $err
    return @{ Job = $j; Proc = $p; Log = $log; Err = $err; T0 = [System.Diagnostics.Stopwatch]::StartNew() }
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
            if ($code -ne 0) { $failed += $r.Job.Mod }
            $msg = "[{0}/{1}] {2} exit={3} {4}s elapsed={5}s" -f $done, $total, $r.Job.Mod, $code, $sec, [math]::Round($sw.Elapsed.TotalSeconds, 1)
            Write-Output $msg
        } else {
            $still += $r
        }
    }
    $running = $still
    if ($running.Count -gt 0) { Start-Sleep -Milliseconds 150 }
}
$sw.Stop()
Write-Output ("DRIVER done modules={0} failed={1} wall={2}s" -f $total, $failed.Count, [math]::Round($sw.Elapsed.TotalSeconds, 2))
if ($failed.Count -gt 0) { Write-Output ("FAILED: " + ($failed -join " ")) }
