# SPDX-License-Identifier: MIT
"""Generate pure Lean input from independently decoded layer-36 complements."""
import argparse
from pathlib import Path
from tail import expand, keys, rel
from hashlib import sha256
def main():
    p=argparse.ArgumentParser()
    p.add_argument("root",type=Path)
    p.add_argument("output",type=Path)
    args=p.parse_args()
    holes=expand(args.root,36,keys())
    assert len(holes)==2862546
    tr=[]
    for a in range(16):
        tr.append([rel(a,i) for i in range(16)])
    order=[[z.index(i) for i in range(1,16)] for z in tr]
    block=bytearray()
    digest=sha256()
    with args.output.open("w",encoding="ascii",newline="\n") as out:
        print("-- Generated data for a finite test. See make_tail.py.",file=out)
        print("import Init\nnamespace NRG",file=out)
        n=0
        for b in sorted(holes):
            a=b.index(0)
            block.append(65+a)
            block.extend(65+b[i] for i in order[a])
            if len(block)>=16*65536:
                digest.update(block)
                print(f'def raw{n} : String := "{block.decode()}"',file=out)
                block.clear()
                n+=1
        if block:
            digest.update(block)
            print(f'def raw{n} : String := "{block.decode()}"',file=out)
            n+=1
        print("def rawTail : ByteArray := ("+" ++ ".join(f"raw{i}" for i in range(n))+").toUTF8",file=out)
        print("end NRG",file=out)
    print("records",len(holes),"encoded bytes",16*len(holes),"sha256",digest.hexdigest())
if __name__=="__main__":
    main()
