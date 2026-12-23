# SPDX-License-Identifier: MIT
"""Decode the sparse complements with pure Python and check the last transitions
on absolute, uncompressed boards. No imports from the enumeration program.
Use Python 3.10+ with assertions enabled.
"""
from itertools import permutations, combinations, product
from math import factorial
from pathlib import Path
from struct import iter_unpack
from operator import itemgetter
from collections import Counter
import argparse

if not __debug__:
    raise SystemExit("enable assertions")
HOME = bytes(range(16))
RED = (1, 2, 3, 4, 8, 10, 12)
BLUE = tuple(i for i in range(1,16) if i not in RED)
CAP = factorial(7)*factorial(8)//2
HALF = factorial(16)//4
def name(b):
    return ''.join(chr(65+i) for i in b)

def maps():
    for sw,sy,sx in product((0,1),(1,-1),(1,-1)):
        t = bytearray()
        for j in range(16):
            y,x = divmod(j,4)
            if sw:
                y,x = x,y
            t.append(4*(sy*y%4)+sx*x%4)
        assert {t[i] for i in RED} == set(RED)
        yield bytes(t)
D4 = tuple(maps())
def reorder(k):
    f = itemgetter(*k)
    return lambda b: bytes(f(b))
def action(t):
    pull = reorder([t.index(i) for i in range(16)])
    lut = bytes.maketrans(HOME,t)
    return lambda b: pull(b).translate(lut)
APPLY = {t:action(t) for t in D4}

def slide(a,d):
    row,col = divmod(a,4)
    line = list(range(col,16,4)) if d%2 else list(range(4*row,4*row+4))
    s = list(range(16))
    for i,p in enumerate(line):
        s[p] = line[(i+(-1 if d<2 else 1))%4]
    return reorder(s)
STEP = [[slide(a,d) for d in range(4)] for a in range(16)]
def play(w,b=HOME):
    for m in w:
        b = STEP[b.index(0)]['RDLU'.index(m)](b)
    return b
def rel(a,i):
    return (i//4-a//4)%4*4+(i%4-a%4)%4
def code(b):
    a = b.index(0)
    return a+sum(v<<(4*rel(a,i)) for i,v in enumerate(b))
def inverse(b):
    a = b.index(0)
    shift = rel(a,0)
    return bytes(rel(a,b.index(rel(shift,i))) for i in range(16))
def orbit(b):
    return {g(u) for g in APPLY.values() for u in (b,inverse(b))}

def keys():
    classes = {}
    for slots in combinations(range(1,16),7):
        for a in range(16):
            choices = {}
            for t in D4:
                k = (t[a]<<16) + sum(1<<t[i] for i in slots)
                choices.setdefault(k,t)
            if min(choices)==(a<<16)+sum(1<<i for i in slots):
                classes[min(choices)] = (a,slots,tuple(choices.values()))
    assert len(classes)==13630
    assert sum(len(x[2]) for x in classes.values())==102960
    return [classes[k] for k in sorted(classes)]

def sign(p):
    return sum(y>x for j,y in enumerate(p) for x in p[j+1:])%2
def table(seq):
    return [(bytes(p),sign(p)) for p in permutations(seq)]
BL, RD = table(BLUE), table(RED)
def decode(a,slots):
    # Permute 0, then the eight blue labels, then the seven red labels
    # directly into their final physical squares. Its absolute sign must
    # equal the parity of the label A's absolute square.
    order = [i for i in range(16) if i not in slots]+list(slots)
    p = [order.index(rel(a,i)) for i in range(16)]
    permute = reorder(p)
    flip = sign(p)^sign(BLUE+RED)^((a//4+a%4)%2)
    def f(index):
        r,c = divmod(index,2560)
        assert r<len(BL) and c<2520
        blue,s = BL[r]
        red,q = RD[2*c]
        if s^q^flip:
            red = RD[2*c+1][0]
        return permute(b'\0'+blue+red)
    return f

def crc_table():
    for v in range(256):
        for _ in range(8):
            v = (v>>1)^((v&1)*0x82f63b78)
        yield v
CRC = tuple(crc_table())
def check_crc(k,data):
    for x in data:
        k = CRC[(k^x)&255]^(k>>8)
    return k

def read_index(root,d,classes):
    lines = (root/f'index{d}.txt').read_text().splitlines()
    assert lines[-1]=='COMMIT' and len(lines)==len(classes)+2
    depth,total,previous,size = map(int,lines[0].split())
    assert depth==d
    intervals = []
    rows = []
    count = 0
    for j,(a,slots,transforms) in enumerate(classes):
        k,off,kind,num,crc = map(int,lines[j+1].split())
        assert k==j and 0<=num<=CAP and 0<=off<=size
        if (a//4+a%4-d)%2:
            assert (off,kind,num,crc)==(0,0,0,0)
            continue
        count += num*len(transforms)
        assert 1<=kind<=3
        length = (0,4*num,12902400,4*(CAP-num))[kind]
        if length:
            intervals.append((off,off+length))
        rows.append((j,off,kind,num,crc))
    end = 0
    for lo,hi in sorted(intervals):
        assert lo==end<hi
        end=hi
    assert end==size and count==total
    return total,previous,size,rows

def expand(root,d,classes):
    total,_,size,rows = read_index(root,d,classes)
    data = (root/f'tail{d}.bin').read_bytes()
    assert size==len(data)
    holes = set()
    for j,off,kind,num,crc in rows:
        assert kind==3
        block = data[off:off+4*(CAP-num)]
        assert crc==check_crc(j,block)
        if not block:
            continue
        a,slots,transforms = classes[j]
        f = decode(a,slots)
        actions = [APPLY[t] for t in transforms]
        prev = -1
        for (x,) in iter_unpack('<I',block):
            assert prev<x
            prev=x
            b=f(x)
            holes.update(g(b) for g in actions)
    assert len(holes)==HALF-total
    print('expanded',d,len(holes),flush=True)
    return holes

def forward(holes):
    # Every new hole has a unique right neighbour among the old holes.
    new = set()
    for right in holes:
        b = STEP[right.index(0)][2](right)
        r,down,left,up = STEP[b.index(0)]
        assert r(b)==right
        if down(b) in holes and left(b) in holes and up(b) in holes:
            new.add(b)
    return new

def save(far,path):
    reps = set()
    sizes = Counter()
    for b in sorted(far):
        assert bytes(sorted(b))==HOME
        g = orbit(b)
        assert b in g and g<=far
        rep = min(g,key=code)
        if rep not in reps:
            sizes[len(g)] += 1
            reps.add(rep)
    assert sum(k*v for k,v in sizes.items())==len(far)
    print('farthest',len(far),'representatives',len(reps),'orbit sizes',sorted(sizes.items()))
    with path.open('w',encoding='ascii',newline='\n') as out:
        for b in sorted(reps):
            print(name(b),code(b),file=out)

def replay(far,log,outpath,d):
    solutions = {}
    for line in log.read_text().splitlines():
        if not line.startswith('hit '):
            continue
        _,board,w,*_ = line.split()
        b = play(w)
        assert name(b)==board and len(w)==d
        def undo(w):
            return w[::-1].translate(str.maketrans('RDLU','LURD'))
        assert play(undo(w))==inverse(b)
        for v in (w,undo(w)):
            for start,sign0 in product(range(4),(1,-1)):
                word = ''.join('RDLU'[(start+sign0*'RDLU'.index(x))%4] for x in v)
                q = play(word)
                assert play(undo(word),q)==HOME
                solutions.setdefault(q,undo(word))
    assert set(solutions)==far
    with outpath.open('w',encoding='ascii',newline='\n') as out:
        for b,w in sorted(solutions.items()):
            print(name(b),w,file=out)
    print('replayed',len(far),'absolute solutions of length',d)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('root',type=Path)
    p.add_argument('full',type=int,help='first full parity depth')
    p.add_argument('--from-depth',type=int)
    p.add_argument('--reps',type=Path)
    p.add_argument('--replay',type=Path)
    p.add_argument('--solutions',type=Path)
    args = p.parse_args()
    full=args.full
    start=args.from_depth or full-2
    assert start<full
    classes=keys()
    assert decode(0,RED)(0)==HOME and name(play('RD'))=='DNBCEAGHIFKLMJOP'
    holes=expand(args.root,start,classes)
    for d in range(start+1,full+1):
        assert holes
        saved = expand(args.root,d,classes)
        assert read_index(args.root,d,classes)[1]==HALF-len(holes)
        assert forward(holes)==saved
        print('absolute four-neighbour check passed',d,flush=True)
        if d==full:
            assert not saved
            far=holes
        holes=saved
    example='LKJIHMFOBACDPENG'
    print('example among farthest',bytes(ord(x)-65 for x in example) in far)
    if args.reps:
        save(far,args.reps)
    if args.replay:
        replay(far,args.replay,args.solutions,full+1)
if __name__=='__main__':
    main()
