"""Check source-independent arithmetic on hits, range coverage and log integrity."""
from pathlib import Path
from math import prod, gcd, log
from collections import Counter
from fractions import Fraction as F
import re
import sys
base=Path(__file__).resolve().parent
def prime(n):
    return n>1 and all(n%k for k in range(2,int(n**0.5)+2) if k<n)
def pp(n):
    p=next(k for k in range(2,n+1) if n%k==0)
    e=0
    while n%p==0:
        n//=p
        e+=1
    assert n==1 and prime(p)
    return p,e
def hit(line,b):
    s=line.split()
    assert s[0::2][:5]==['hit','a','b','K','heads']
    n,a,bb,K=map(int,s[1:8:2])
    assert bb==b and len(s)==9+b and a>0
    odd=[]
    heads=[]
    for pair in s[9:]:
        x,y=map(int,pair.split('-'))
        assert y>=x>=3 and x%2
        heads.append(x)
        while x<=y:
            odd.append(x)
            x=2*x-1
        assert odd[-1]==y
    assert heads==sorted(t for t in odd if (t+1)//2 not in odd)
    pows=[pp(t) for t in odd]
    assert len({p for p,e in pows})==len(odd)
    assert n==prod(odd)*2**a and (2**a+1)*prod(t+1 for t in odd)==2*n
    assert a+sum(e for p,e in pows)-2*(1+len(pows))+3==K
    return n
def check(kind):
    args=[line.split() for line in (base/(kind+'.args')).read_text().splitlines()]
    raw=(base/(kind+'.log')).read_text().splitlines()
    off=0
    ranges=[]
    found=[]
    checked=Counter()
    visits=Counter()
    high=Counter()
    for key,*cmd in args:
        b=int(cmd[0])
        checked[b]+=1
        assert raw[off]=="run "+key+" "+" ".join(cmd)
        off+=1
        if b==9:
            lo,hi,part,mod,rem,*tail=map(int,cmd[1:])
            t,u,v,w=tail or [0,2**64-1,0,2**64-1]
            expected=f"second [{lo},{hi}) part {part} mod {mod} rem {rem} third [{t},{u}) fourth [{v},{w})"
            assert raw[off]==expected and mod in (1,8)
            off+=1
            ranges.append((lo,hi,part,mod,rem,t,u,v,w))
        else:
            assert len(cmd)==1
        count=0
        while raw[off].startswith('hit '):
            found.append(hit(raw[off],b))
            off+=1
            count+=1
        assert re.fullmatch(rf'b {b} solutions {count} lasttests [0-9]+',raw[off])
        off+=1
        for s in range(b,-1,-1):
            l=raw[off].split()
            assert l[0:3]==['s',str(s),'nodes'] and l[4]=='trials' and l[6]=='hi'
            limits=list(map(int,l[7:]))
            assert len(limits)==s+1 and min(limits)>=0
            if s==b: assert int(l[3])==1
            if b==9:
                visits[s]+=int(l[3])
                high[s]=max(high[s],max(limits))
            off+=1
    assert off==len(raw)
    assert set(checked)==set(range(1,10)) and all(checked[i]==1 for i in range(1,9))
    assert sorted(found)==[6,60,90,87360,146361946186458562560000]
    # s=8,7,6 bounds are recorded before selecting/filtering heads 2,3,4.
    assert high[8]<1000 and high[7]<10**6 and high[6]<10**9
    assert all(lo<=3 and hi>=1000 for lo,hi,p,*_ in ranges if p==1)
    assert all(lo<=7<hi for lo,hi,p,*_ in ranges if p==2)
    # For part 2 head 2 must equal 7. All part 1 runs are unrestricted
    # over the entire admissible second-head range.
    for p in (1,2):
        box=[z for z in ranges if z[2]==p]
        def endpoints(index, cap):
            return sorted({0,cap}|{x for z in box for x in z[index:index+2] if 0<x<cap})[:-1]
        for i in endpoints(5,10**6):
            for j in endpoints(7,10**9):
                for r in (1,3,5,7):
                    assert sum(t<=i<u and v<=j<w and r%m==k for l,h,_,m,k,t,u,v,w in box)==1
    print(kind,'hits',*sorted(found))
    print(kind,'b9 jobs',len(ranges),'max allowed x2 x3 x4',high[8],high[7],high[6])
    print(kind,'b9 calls by s=9..0 (prefixes may repeat between jobs)',*[visits[s] for s in range(9,-1,-1)])
    print(kind,'b9 max raw head bound',max(high.values()))
def growth():
    c=F(8,3)
    A=prod(1-F(1,p*(p-1)) for p in range(2,101) if prime(p))
    assert A*F(99,100)>F(35,100) and A<F(40,100)
    # 2*atanh(1/3) with upper bound for the geometric tail.
    z=sum(F(2,(2*i+1)*3**(2*i+1)) for i in range(10))
    assert F(69,100)<z<z+F(9,4*3**21)<F(7,10)
    assert 1+F(69,40)>c and 1+F(7,10)/F(35,100)==3
    print('growth constants: 8/3 < c0 < 3 verified by rational bounds')
if __name__=='__main__':
    assert __debug__
    for name in ('main','check'):
        check(name)
    growth()
    print('OK')
