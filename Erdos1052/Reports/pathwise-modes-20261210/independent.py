from fractions import Fraction
from math import isqrt,prod,gcd
from itertools import product

def sieve(N):
    b=bytearray(b'\x01')*(N+1); b[:2]=b'\x00\x00'
    for i in range(2,isqrt(N)+1):
        if b[i]: b[i*i::i]=b'\x00'*((N-i*i)//i+1)
    return [i for i in range(N+1) if b[i]]

def as_base(x):
    for p in sieve(x):
        y=p
        while y<x:y*=p
        if y==x:return p
    return None

def solve(a):
    out=[]; nodes=0
    def visit(N,D,t,last,used,items):
        nonlocal nodes
        nodes+=1
        if N==D:
            if t==0:out.append(2**a*prod(items))
            return
        if N<D or not t:return
        x=last+2
        while D*(x+1)**t>=N*x**t:
            h=0;y=x+1
            while y%2==0:h+=1;y//=2
            if h<=t:
                p=as_base(x)
                if p is not None and p not in used:
                    visit(N*x,D*(x+1),t-h,x,used|{p},items+[x])
            x+=2
    visit(2**(a+1),2**a+1,a+1,1,set(),[])
    return nodes,out

def cap(M,excluded,exp):
    N,D=M,M-1
    for p in sieve(M):
        if p==2 or p in excluded:continue
        x=p**exp(p);N*=x+1;D*=x
    return N,D

def less(N,D,t,u):assert N*u<D*t

if __name__=='__main__':
    M=2000
    for s,t,u in [((3,5,7),64,33),((3,5,7,17),512,257),((3,5,11,13),512,257)]:
        N,D=cap(M,set(s),lambda p:2)
        N*=prod(p+1 for p in s);D*=prod(s)
        less(N,D,t,u)
        print('cap',s,'PASS')
    N,D=cap(M,{3,5,7,13},lambda p:3 if p in (11,19) or p%5 in (2,3) else 2)
    less(290*N,289*D,260,257);print('square restriction PASS')
    ans=[]
    for a in range(1,8):
        nodes,ns=solve(a);ans+=ns;print('a',a,'nodes',nodes,'solutions',ns)
    assert sorted(ans)==[6,60,90,87360]
    valid=0;maxblocks=0
    for k in range(13):
        for word in product((2,3),repeat=k):
            for start in range(1,5):
                r=start
                for m in word:
                    r=(m*r-1)%5
                    if r==0:break
                else:
                    b=int(bool(word))+sum(x!=y for x,y in zip(word,word[1:]));assert b<=5
                    valid+=1;maxblocks=max(maxblocks,b)
    print('valid residue words',valid,'max blocks',maxblocks)
    returns=0
    for p in sieve(100):
        if p==2:continue
        for m in range(2,100,2):
            if gcd(p,m)!=1:continue
            x=0
            for i in range(1,p+1):
                x=(m*x-1)%p
                if x==0:break
            assert x==0;returns+=1
    print('affine return checks',returns)
    print('PASS')
