@echo off
setlocal
powershell.exe -NoLogo -NoProfile -ExecutionPolicy Bypass -File "%~dp0Run-RHStage.ps1" %*
exit /b %ERRORLEVEL%
