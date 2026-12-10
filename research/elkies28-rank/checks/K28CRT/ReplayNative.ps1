# Windows-native replay using clang++ and the explicit GMP DLL; never WSL.
[CmdletBinding(DefaultParameterSetName='Verify')]
param(
    [Parameter(ParameterSetName='Rows', Mandatory=$true)]
    [string]$RowCheckDirectory,
    [Parameter(ParameterSetName='BuildOnly', Mandatory=$true)]
    [switch]$BuildOnly,
    [Parameter(ParameterSetName='SelfTest', Mandatory=$true)]
    [switch]$SelfTest,
    [string]$GmpDll = (Join-Path $HOME '.julia/juliaup/julia-1.13.4+0.x64.w64.mingw32/bin/libgmp-10.dll'),
    [string]$BuildDirectory = (Join-Path ([IO.Path]::GetTempPath()) 'k28-gmp-native'),
    [string]$Python = ''
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$PSNativeCommandUseErrorActionPreference = $true
$env:PYTHONDONTWRITEBYTECODE = '1'
$env:PYTHONUTF8 = '1'
$env:UV_CACHE_DIR = if ($env:UV_CACHE_DIR) { $env:UV_CACHE_DIR } else { Join-Path $env:TEMP 'k28-uv-cache' }
$Builder = Join-Path $PSScriptRoot 'BuildNativeGmp.py'
if ([string]::IsNullOrEmpty($Python)) {
    $uv = Get-Command uv -ErrorAction SilentlyContinue
    if ($uv) { $PythonCmd = @($uv.Source); $PythonArgs = @('run', '--no-project', 'python', '-B') }
    else { $PythonCmd = @((Get-Command python -ErrorAction Stop).Source); $PythonArgs = @('-B') }
} else { $PythonCmd = @($Python); $PythonArgs = @('-B') }
$Arguments = @($Builder, '--build-dir', $BuildDirectory, '--dll', $GmpDll)
if ($RowCheckDirectory) {
    $Arguments += @('--row-inputs')
    foreach ($Name in 'source.sparse','minor.ids','all.ops','extra4.cert') {
        $Path = Join-Path $RowCheckDirectory $Name
        if (-not (Test-Path -LiteralPath $Path -PathType Leaf)) { throw "Missing actual row-check input: $Path" }
        $Arguments += $Path
    }
}
$Start = [DateTime]::UtcNow
"NATIVE_GMP_BUILD_START UTC=$($Start.ToString('o'))"
& @PythonCmd @PythonArgs @Arguments
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
"NATIVE_GMP_BUILD_OK START_UTC=$($Start.ToString('o')) END_UTC=$([DateTime]::UtcNow.ToString('o'))"
