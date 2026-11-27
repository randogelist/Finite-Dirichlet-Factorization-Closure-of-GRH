@echo off
setlocal EnableExtensions DisableDelayedExpansion
if /i "%~nx0"=="Run.cmd" if exist "%~dp0Run-NativeRH.ps1" if exist "%~dp0Sync-NativeRH.ps1" goto launch

rem A single downloaded copy of this file can also start the session.
set "checkout=%LOCALAPPDATA%\RHNativeLauncher-v6"
set "branch=release/rh-native-windows-v6"
set "remote=https://github.com/randogelist/Finite-Dirichlet-Factorization-Closure-of-GRH.git"
if exist "%checkout%\.git" goto update
git -c core.longpaths=true clone --depth 1 --single-branch --branch "%branch%" "%remote%" "%checkout%"
if errorlevel 1 exit /b 1
goto runCheckout

:update
rem This directory is dedicated to the native launcher. Leave other branches and edits alone.
set "actualBranch="
for /f "delims=" %%b in ('git -C "%checkout%" branch --show-current') do set "actualBranch=%%b"
if /i not "%actualBranch%"=="%branch%" (
    echo Expected branch %branch% in "%checkout%". 1>&2
    exit /b 1
)
git -c core.longpaths=true -C "%checkout%" pull --ff-only "%remote%" "%branch%"
if errorlevel 1 exit /b 1
:runCheckout
if not exist "%checkout%\migration\rh-native\windows\Run-NativeRH.ps1" (
    echo Native launcher missing from "%checkout%". 1>&2
    exit /b 1
)
powershell.exe -NoLogo -NoProfile -ExecutionPolicy Bypass -File "%checkout%\migration\rh-native\windows\Run-NativeRH.ps1" %*
exit /b %errorlevel%

:launch
powershell.exe -NoLogo -NoProfile -ExecutionPolicy Bypass -File "%~dp0Run-NativeRH.ps1" %*
exit /b %errorlevel%
