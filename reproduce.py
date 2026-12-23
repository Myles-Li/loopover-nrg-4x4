# SPDX-License-Identifier: MIT
"""Quick verification with the standard library, or a fresh x64 CPU rerun."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import platform
import shutil
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parent
PY=[sys.executable,"-B"]
ENV=os.environ.copy()

def run(cmd,log=None):
    print(">",subprocess.list2cmdline([str(x) for x in cmd]),flush=True)
    if log is None:
        subprocess.run(cmd,cwd=ROOT,env=ENV,check=True)
    else:
        with log.open("w",encoding="utf8",newline="\n") as out:
            with subprocess.Popen(cmd,cwd=ROOT,env=ENV,stdout=subprocess.PIPE,text=True) as proc:
                for line in proc.stdout:
                    print(line,end="",flush=True)
                    out.write(line)
                if proc.wait():
                    raise SystemExit(f"process failed, see {log}")

def same(file,other):
    if (ROOT/file).read_bytes()!=other.read_bytes():
        raise SystemExit(f"mismatch between {file} and {other}")
    print("PASS exact match",file,flush=True)

def counts(folder,logs,out):
    run(PY+["verification/counts.py",folder]+[logs/name for name in
        ["sparse.log","layers26.log","layers29.log"]]+["--output",out])
    same("distances.csv",out)

def quick():
    with TemporaryDirectory(prefix="nrg-check-") as folder:
        work=Path(folder)
        counts("checkpoints",Path("records"),work/"counts.csv")
        run(PY+["verification/tail.py","checkpoints","38","--replay","records/solve.log",
            "--solutions",work/"sol.txt"])
        same("solutions.txt",work/"sol.txt")
        run(PY+["verification/orbits.py","solutions.txt","records/farthest.reps",
                "records/nine.log","--output",work/"orb.csv"])
        same("orbits.csv",work/"orb.csv")
    print("Quick checks passed. These checks use the supplied depth-36 list.",flush=True)

def compile_tools(work):
    if platform.machine().lower() not in ("x86_64","amd64"):
        raise SystemExit("C++ reruns need x86-64 with POPCNT, SSE4.2 and BMI2")
    ENV.update(TEMP=str(work),TMP=str(work),TMPDIR=str(work))
    names="sparse layers direct meet39 edge_audit bitmap_audit solve".split()
    if os.name=="nt":
        if shutil.which("cl"):
            run(["cmd.exe","/d","/c","build.cmd",work])
        else:
            finder=Path(os.environ["ProgramFiles(x86)"])/"Microsoft Visual Studio/Installer/vswhere.exe"
            if not finder.is_file():
                raise SystemExit("Install Visual Studio 2022 Build Tools with Desktop development with C++")
            base=subprocess.check_output([finder,"-latest","-products","*","-requires",
                "Microsoft.VisualStudio.Component.VC.Tools.x86.x64","-property","installationPath"],
                text=True).strip()
            vs=Path(base)/"VC/Auxiliary/Build/vcvars64.bat"
            if not vs.is_file():
                raise SystemExit("C++ build tools not found")
            ENV.update(NRG_VS=str(vs),NRG_WORK=str(work))
            call=work/"compile.cmd"
            call.write_text('@echo off\ncall "%NRG_VS%" >nul\nif errorlevel 1 exit /b 1\n'
                            'call build.cmd "%NRG_WORK%"\nexit /b %errorlevel%\n',encoding="ascii")
            run(["cmd.exe","/d","/c",call])
    else:
        for name in names:
            run([os.environ.get("CXX","g++"),"-std=c++20","-O3","-march=native",
                 "-fno-strict-aliasing","-fopenmp","src/"+name+".cpp","-o",work/name])
    return {x:work/(x+(".exe" if os.name=="nt" else "")) for x in names}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    m=ap.add_mutually_exclusive_group()
    m.add_argument("--smoke",action="store_true",help="build and test the C++ tools")
    m.add_argument("--full",action="store_true",help="repeat the large enumeration and compare the lists")
    ap.add_argument("--scratch",type=Path,help="new directory on a fast local drive")
    a=ap.parse_args()
    if not (a.smoke or a.full):
        quick()
        return
    if not a.scratch:
        ap.error("please specify a new --scratch directory")
    w=a.scratch.resolve()
    if w.exists():
        ap.error("use a new --scratch directory so that no previous work is overwritten")
    if a.full and shutil.disk_usage(w.parent).free<320_000_000_000:
        ap.error("allow 320 GB free on the selected scratch drive")
    w.mkdir()
    exe=compile_tools(w)
    run([exe["sparse"],"13"],w/"shallow.log")
    run([exe["meet39"],"18"],w/"meet.log")
    run([exe["edge_audit"],"4"],w/"edges.log")
    run([exe["bitmap_audit"],"src/layers.cpp"],w/"packing.log")
    if a.smoke:
        print("C++ smoke checks passed.",flush=True)
        return
    sweep=w/"sweep"
    sweep.mkdir()
    run([exe["sparse"],"25",w/"early25.bin"],w/"sparse.log")
    run([exe["layers"],sweep,"26","28"],w/"layers26.log")
    run([exe["layers"],sweep,"29","47"],w/"layers29.log")
    run(PY+["verification/compare36.py",sweep])
    counts(sweep,w,w/"distances.csv")
    run(PY+["verification/tail.py",sweep,"38","--reps",w/"reps.txt"])
    run([exe["solve"],w/"reps.txt","39"],w/"solve.log")
    run(PY+["verification/tail.py",sweep,"38","--replay",w/"solve.log","--solutions",w/"answers.txt"])
    run(PY+["verification/orbits.py","solutions.txt","records/farthest.reps",
            "records/nine.log","--exe",exe["direct"],"--output",w/"orbits.csv"])
    same("orbits.csv",w/"orbits.csv")
    print("Full rerun passed. Kept the restart file and logs in",w)

if __name__=="__main__":
    t=time.monotonic()
    main()
    print(f"Finished in {time.monotonic()-t:.1f} seconds")
