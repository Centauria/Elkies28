param(
    [Parameter(Mandatory=$true)][string]$FilesFile,
    [int]$Concurrency = 4,
    [string]$OutDir = "",
    [string]$LogDir = "research/elkies28-rank/generation/route-e/cert/scratch/buildlogs",
    [int]$LeanThreads = 2
)
$ErrorActionPreference = "Stop"
$root = (Get-Location).Path
$files = Get-Content $FilesFile | Where-Object { $_.Trim() -ne "" }
if ($OutDir -ne "") { New-Item -ItemType Directory -Force -Path $OutDir | Out-Null }
New-Item -ItemType Directory -Force -Path $LogDir | Out-Null
$env:LEAN_NUM_THREADS = "$LeanThreads"
$sw = [System.Diagnostics.Stopwatch]::StartNew()
$queue = [System.Collections.Queue]::new()
$files | ForEach-Object { $queue.Enqueue($_) }
$running = @()
$done = 0
$failed = 0
$total = $files.Count
$results = @()
function Start-One($f) {
    $base = [System.IO.Path]::GetFileNameWithoutExtension($f)
    $log = Join-Path $LogDir "$base.log"
    $args = @("env", "lean", $f)
    if ($OutDir -ne "") {
        $o = Join-Path $OutDir "$base.olean"
        $args += @("-o", $o)
    }
    $p = Start-Process -FilePath "lake" -ArgumentList $args -NoNewWindow -PassThru -RedirectStandardOutput $log -RedirectStandardError "$log.err"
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
            $sec = [math]::Round($r.T0.Elapsed.TotalSeconds, 2)
            $r.Proc.WaitForExit()
            $code = $r.Proc.ExitCode
            if ($code -ne 0) { $failed++ }
            $done++
            $results += [pscustomobject]@{ file = $r.File; exit = $code; seconds = $sec }
            Write-Output ("[{0}/{1}] {2} exit={3} {4}s" -f $done, $total, $r.Base, $code, $sec)
        } else {
            $still += $r
        }
    }
    $running = $still
    if ($running.Count -gt 0) { Start-Sleep -Milliseconds 200 }
}
$sw.Stop()
Write-Output ("BATCH_DONE files={0} failed={1} wall={2}s concurrency={3}" -f $total, $failed, [math]::Round($sw.Elapsed.TotalSeconds, 2), $Concurrency)
$results | Sort-Object file | Export-Csv -NoTypeInformation -Encoding utf8 (Join-Path $LogDir ("results_" + [System.IO.Path]::GetFileNameWithoutExtension($FilesFile) + ".csv"))
