"""Seeded independent arithmetic regression; size>=3 cuts have a symbolic proof."""
from check import block
from random import Random
rng=Random(60123);count=0;types=set();maxa=0
for _ in range(20000):
    a=rng.randint(4,90);T=rng.randint(a+1,(3*a-1)//2);b=rng.randint(2*a+1,10*a*a)
    L=a+b-2
    if T%3:
        Q=(3*a*b-T*L+3*T-1)//(3*T);c=3*Q
    else:
        N=T//3;c=(a*b-N*L+N-1)//N
        if c%2==0:continue
    if not(a<=b<c<(a-1)*(b-1) and c>L):continue
    R=(a*b*c+L+c-1)//(L+c)
    if 3*R!=T*c:continue
    for offset in {0,rng.randrange(a)}:
        slack,_=block(a,b,c,R,T,offset=offset,allcuts=False)
        assert slack>=0,(a,b,c,T,offset,slack)
        count+=1
    types.add(T%3);maxa=max(maxa,a)
    if count>=1000:break
assert count>=1000 and types=={0,1,2}
print('PASS seeded cuts',count,'width-three blocks; max short axis',maxa,'; T mod 3',sorted(types))
