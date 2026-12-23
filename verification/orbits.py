# SPDX-License-Identifier: MIT
"""Recover the D4 classes and verify independent two-ball receipts."""
import argparse
import csv
from pathlib import Path
import subprocess
from tail import name, HOME, play, APPLY, inverse

def main():
    p=argparse.ArgumentParser()
    p.add_argument("solutions",type=Path)
    p.add_argument("reps",type=Path)
    p.add_argument("log",type=Path)
    p.add_argument("--exe",type=Path,help="run the independent breadth-first checks again")
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    sols=dict(s.split() for s in args.solutions.read_text().splitlines())
    assert len(sols)==40
    receipts={}
    for row in args.log.read_text().splitlines():
        t,b,h,no,m,e,q,n,_,sec=row.split()
        assert (t,h,no,m,q)==('target','overlap','0','central_edges','shortest_words')
        assert b not in receipts and float(sec)>0
        receipts[b]=(int(e),int(n))
    reps=[s.split()[0] for s in args.reps.read_text().splitlines()]
    assert len(reps)==len(receipts)==9 and set(receipts)==set(reps)
    seen=set()
    counts=[]
    for s in reps:
        b=bytes(ord(x)-65 for x in s)
        images={g(b) for g in APPLY.values()}
        assert inverse(b) in images
        assert not (seen & images)
        for a in images:
            w=sols[name(a)]
            assert len(w)==39 and play(w,a)==HOME
        seen.update(images)
        e,n=receipts[s]
        if args.exe:
            log=subprocess.check_output([str(args.exe.resolve()),s,sols[s]],text=True)
            assert log.splitlines()[-1].split()[:8]==[
                'target',s,'overlap','0','central_edges',str(e),'shortest_words',str(n)]
        counts.append((s,len(images),e,n))
        print(*counts[-1],flush=True)
    assert {name(b) for b in seen}==set(sols)
    assert sorted(x[1] for x in counts)==[4]*8+[8]
    if args.output:
        with args.output.open('w',encoding='ascii',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(['board','orbit_size','central_edges','shortest_words'])
            w.writerows(counts)
    print('PASS 9 classes cover all 40 boards')
if __name__=='__main__':
    main()
