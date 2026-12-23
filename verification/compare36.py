# SPDX-License-Identifier: MIT
"""Compare a second depth-36 run to the list actually used in the Lean test."""
import argparse
import hashlib
from pathlib import Path
from tail import expand, keys

def digest(boards):
    h=hashlib.sha256()
    for b in sorted(boards):
        h.update(b)
    return h.hexdigest()

def main():
    p=argparse.ArgumentParser()
    p.add_argument("rerun",type=Path,help="directory containing index36.txt and tail36.bin")
    p.add_argument("--reference",type=Path,default=Path(__file__).resolve().parents[1]/"checkpoints")
    a=p.parse_args()
    classes=keys()
    left=expand(a.reference,36,classes)
    right=expand(a.rerun,36,classes)
    assert len(left)==2862546
    print("reference boards SHA-256",digest(left))
    print("rerun boards SHA-256    ",digest(right))
    if left!=right:
        print("missing from reference",len(right-left))
        print("extra in reference",len(left-right))
        raise SystemExit("different physical boards")
    print("PASS set equality on all 2,862,546 physical boards")
if __name__=="__main__":
    main()
