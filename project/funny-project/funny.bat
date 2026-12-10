@echo off
rem Obochka CLI komilyatora Funny (Python-realizaciya).
rem Ispolzovanie: funny.bat <tokens|ast|interp|tac|cfg|opt|compile|run|vc|smt|verify|check> <file.funny> ...
rem Ekvivalent: python -m funny <komanda> ...
rem Komanda "run" dopolnitelno trebuet java v PATH.
setlocal
cd /d "%~dp0"
where py >nul 2>nul
if %errorlevel% equ 0 (
    py -m funny %*
) else (
    python -m funny %*
)
exit /b %errorlevel%
