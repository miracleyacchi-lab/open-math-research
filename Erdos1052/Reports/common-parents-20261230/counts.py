"""Exact rational postprocessing. Run in this directory of the repository."""
from fractions import Fraction as F
from pathlib import Path
from math import prod, isqrt
assert __debug__
Q = 10**14
for a in range(2, 50, 2):
    assert (1+F(1, 2**a))*prod(1+F(1, 6*j+1) for j in range(1, a+2)) < 2
lo = sum(F(2, (2*j+1)*3**(2*j+1)) for j in range(20))-F(1, 2**50)
assert lo > F(69314718055990, Q)
assert Q%5000==Q%10000==Q%40000==0
print('a >= 50 and log(2) - 2^-50 > 69314718055990 / 10^14')
prev = Path('../short-chains-20261230')
basic={}
for line in (prev/'tail.log').read_text().splitlines():
    l,b,p,a,c,w,total=map(int,line.split())
    assert total==p+a+c+w
    basic[l]=(b,p+a+c,w)
assert 'total times 1e15, ceiling 22967' in (prev/'forty_tail.log').read_text()
def penalties(k):
    val = {39:F(22968,10**15),0:F(0)}
    assert Q%k==0
    for f in ['w4.log','w6.log','w10.log']:
        header,prices,*data=(prev/f).read_text().splitlines()
        keys=list(map(int,prices.split()[1:]))
        assert int(header.split()[4])==10**18
        for line in data:
            l,_,_,_,*window=map(int,line.split())
            assert len(keys)==len(window)
            b,tail,w=basic[l]
            assert int(header.split()[1])==b and w==window[keys.index(1)]
            val[l-1]=F(tail+window[keys.index(k)],10**18)
    return val
lengths = [3,4,5,6,7,8,9,10,12,15,17,39,0]
primes = [p for p in range(5, 1000) if all(p%d for d in range(2, isqrt(p)+1))]
print('s k bounds for L =', *lengths, '(0 = all), then floor(10^10 * harmonic lower bound at L=9)')
cert = {}
for label, k, expected in [('small',40000,6), ('cover',5000,14)]:
    tails=penalties(k)
    lines = Path(label+'.log').read_text().splitlines()
    assert 'price 1/'+str(k)+' ' in lines[0] and len(lines)==expected+1
    cap = F(-(-Q//k), Q)
    for line in lines[1:]:
        t=line.split()
        assert t[:2]==['R','<='] and t[-1]=='certified'
        s=int(t[2])
        v=int(t[t.index('maxUpper')+1])
        assert 0<v<int(t[t.index('threshold')+1])<=69314718055990
        r = {L:lo-F(v,Q)-tails[L] for L in lengths}
        c = {L:max(0, r[L]//cap+1) for L in lengths}
        assert len(primes)>=s
        M=prod(F(p,p-1) for p in primes[:s])
        d=max(0,r[9])
        h=d/(F(5,3)*M+d)
        print(s,k,*(c[L] for L in lengths),h*10**10//1)
        cert[k,s]=c
for L in lengths:
    print('union lower bound',L,1+max((s for (_,s),c in cert.items() if c[L]),default=-1))
assert cert[5000,111][39]>0 and cert[5000,110][9]>0
