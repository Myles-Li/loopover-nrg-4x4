@echo off
rem SPDX-License-Identifier: MIT
rem Use an x64 Developer Command Prompt for Visual Studio 2022.
setlocal
if "%~1"=="" exit /b 2
set "out=%~f1"
if not exist "%out%" mkdir "%out%"
if not exist "%out%" exit /b 3
set "TMP=%out%"
set "TEMP=%out%"
for %%s in (sparse layers direct meet39 edge_audit bitmap_audit solve) do (
  cl.exe /nologo /EHsc /std:c++20 /O2 /openmp /W4 /utf-8 /Fo"%out%\%%s.obj" /Fe"%out%\%%s.exe" "%~dp0src\%%s.cpp"
  if errorlevel 1 exit /b 1
)
exit /b 0
