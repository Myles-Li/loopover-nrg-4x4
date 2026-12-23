# SPDX-License-Identifier: MIT
"""Build the Lean proof modules in order, using a fresh scratch directory."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import time

root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument("scratch",type=Path)
ap.add_argument("--lean",default="lean")
ap.add_argument("--lower-only",action="store_true")
args=ap.parse_args()
out=args.scratch.resolve()
out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()):
    raise SystemExit("provide a fresh empty scratch directory")
env=os.environ.copy()
env["LEAN_PATH"]=str(out)
env["TEMP"]=env["TMP"]=str(out)
def call(cmd,wd=root):
    start=time.monotonic()
    print("Running",Path(cmd[-1]).name,flush=True)
    subprocess.run(cmd,cwd=wd,check=True,env=env)
    print(f"elapsed {time.monotonic()-start:.2f} s",flush=True)
def build(name):
    wd=out if name=="RawTail" else root/"verification"
    call([args.lean,"-j","1","-o",str(out/(name+".olean")),name+".lean"],wd)
subprocess.run([args.lean,"--version"],env=env,check=True)
for name in ["Proof","Lower","Enumeration","Separation","Lower39"]:
    build(name)
if not args.lower_only:
    call([sys.executable,"-B","verification/make_tail.py","checkpoints",str(out/"RawTail.lean")])
    for name in ["RawTail","Exit","ExitTest","Conclusion"]:
        build(name)
print("All selected modules compiled.")
