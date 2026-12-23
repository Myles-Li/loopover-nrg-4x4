# SPDX-License-Identifier: MIT
"""Recompute weighted distance counts from committed block indices."""
from pathlib import Path
from argparse import ArgumentParser
from math import factorial
import csv,re
from tail import keys,read_index,HALF

def main():
    p=ArgumentParser()
    p.add_argument("indices",type=Path)
    p.add_argument("logs",nargs='+',type=Path)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    classes=keys()
    counts=[1]
    nby=[1,0]
    running=[1]
    full=None
    for log in args.logs:
        for line in log.read_text().splitlines():
            if line.startswith("depth "):
                r=re.match(r"depth (\d+) layer (\d+) cumulative (\d+) ",line)
                d,num,total=map(int,r.groups())
                assert d==len(counts) and num>0 and full is None
                if d>=26:
                    t,last,size,rows=read_index(args.indices,d,classes)
                    assert last==nby[1-d%2] and t==total
                    assert int(re.search(r"storedBytes (\d+)",line).group(1))==size
                    assert int(re.search(r"missing (\d+)",line).group(1))==HALF-total
                assert nby[d%2]+num==total<=HALF
                nby[d%2]=total
                counts.append(num)
                running.append(sum(nby))
                if total==HALF:
                    full=d
                    assert 0<nby[1-d%2]<HALF
            if line.startswith("first full parity "):
                r=re.fullmatch(r"first full parity (\d+) proposed diameter (\d+) far count (\d+)",line)
                d,diam,last=map(int,r.groups())
                assert d==full and diam==d+1==len(counts) and last==HALF-nby[1-d%2]
                counts.append(last)
                running.append(sum(nby)+last)
    assert sum(counts)==factorial(16)//2==running[-1]
    assert sum(counts[::2])==sum(counts[1::2])==HALF
    assert len(counts)==full+2
    rows=list(zip(range(len(counts)),counts,running))
    if args.output:
        with args.output.open("w",newline="",encoding="ascii") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(["distance","count","at_most"])
            w.writerows(rows)
    for row in rows:
        print(*row)
    print("mean",sum(i*v for i,v,_ in rows)/running[-1])
    print("median",next(i for i,v,r in rows if 2*r>=running[-1]))
    print("diameter",full+1,"extremal",counts[-1],"one in",running[-1]/counts[-1])
    print("PASS weighted layer sequence and both parity totals")
if __name__=="__main__":
    main()
