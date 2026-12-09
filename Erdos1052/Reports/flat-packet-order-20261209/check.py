from math import lcm
from collections import defaultdict
P=(3,5,7,11,13)
M=lcm(*P,*(p-1 for p in P));T=8;D=1<<T;MASK=(1<<D)-1

def prefixes(m,t,force=False):
    if any((m+t)%p==0 for p in P):return set()
    r=tuple((pow(2,m+t,p)-1)%p for p in P)
    if 0 in r:return set()
    ans=set()
    def visit(z,s,r):
        ans.add(s)
        for h in range(1,T-z+1,2):
            rr=tuple((pow(2,h,p)*v-1)%p for p,v in zip(P,r))
            if 0 not in rr:visit(z+h,s+(1<<(T-z-h)),rr)
    if force:
        r=tuple((2*v-1)%p for p,v in zip(P,r))
        if 0 not in r:visit(t+1,(1<<(T-t))+(1<<(T-t-1)),r)
    else:visit(t,1<<(T-t),r)
    return ans

stats=defaultdict(lambda:[0,0,0,None])
for m in range(0,M,4):
    if m%3==2 or m%5 not in (0,2,3):continue
    st=stats[m%3];st[0]+=1
    first=prefixes(m,1,True)
    if not first:continue
    st[1]+=1;s=sum(1<<v for v in first)
    for t in (3,5,7):
        old=s
        for v in prefixes(m,t):s|=old<<v
        s&=MASK
    if s:
        v=s.bit_length()-1
        if v>st[2]:st[2]=v;st[3]=m
print(M,dict(stats))
assert M==60060 and stats[0][:3]==[3003,2160,255] and stats[1][:3]==[3003,2160,250]
from fractions import Fraction as F
x=F(1,256); y=F(1,65536); S=x**3/(1-x*x)
C=F(1180591620717411303424,600933325557896522919)
checks=[C*(1+x)/(1-S)<2, (1+x)/(1-x*x-x**3)<2,
        1/(3-x)<1-2*x*x,F(23,24)/(1-F(23,24)*x)<1-2*x*x,
        1/(1-x/2)<F(3,2), (1-F(1,384))/(1-y)+y<1-F(1,768),
        (1-F(1,768))/(1-y)<1-F(1,1536),F(1,1536)>2*y*y,
        (2-F(1,2**35))*(1+2*F(1,2**40))<2]
assert all(checks)
print('exact endpoint inequalities',len(checks),'PASS')
