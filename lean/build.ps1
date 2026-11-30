# 单文件编译：绕开 `lake env`（本沙箱里它可能卡在 lake 的 git 子进程上）
# 用法： powershell -NoProfile -ExecutionPolicy Bypass -File .\build.ps1 probe\Api.lean

param([string]$File = 'CIS.lean')

$ErrorActionPreference = 'Continue'
$root = $PSScriptRoot

$dirs = @((Join-Path $root '.lake\build\lib\lean'))
Get-ChildItem (Join-Path $root '.lake\packages') -Directory -ErrorAction SilentlyContinue | ForEach-Object {
    $p = Join-Path $_.FullName '.lake\build\lib\lean'
    if (Test-Path $p) { $dirs += $p }
}

$env:LEAN_PATH = ($dirs -join ';')
$env:GIT_CONFIG_GLOBAL = Join-Path $root 'gitconfig'
$env:CURL_HOME = Join-Path $root '.curlenv'
$env:MATHLIB_CACHE_DIR = Join-Path $root '.cache-mathlib'

$lean = Join-Path $env:USERPROFILE '.elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe'
if (-not (Test-Path $lean)) { $lean = (Get-Command lean -ErrorAction Stop).Source }

$target = if (Test-Path $File) { (Resolve-Path $File).Path } else { Join-Path $root $File }

$sw = [Diagnostics.Stopwatch]::StartNew()
& $lean $target
$code = $LASTEXITCODE
Write-Host ("exit={0}  elapsed={1}s" -f $code, [math]::Round($sw.Elapsed.TotalSeconds, 0))
exit $code
