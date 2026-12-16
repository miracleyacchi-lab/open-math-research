import sys,os
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'mosaicScope34'))
from scope import *
import math,collections
def wider(a,b,r,q):
    if q<=4:
        p=charge(a,b,r,q)
        if allowed(a,b,r,q,p): return p,'base'
        return
    l=a+b-2
    p=(q*(a*b-r)+l-1)//l
    s=p-q
    d=2+(a-4)%q
    if 1<=s and s+2<=q and s+2<=a and d*(q-1)<=b:
        if s*s<=q:return p,'ribbon'
        if s<=d and q%s<=q//s+1:return p,'balanced'
    if 1<=s and (a-3)%q==0 and q<=a and q-1<=b and (s+1)*(s+2)+1<=q: return p,'three'
    if 1<=s and s+2<=q and s+2<=a and (a-2)*(q-1)<=b and q%s<=q//s+1:return p,'full'
    if q<=s and 2*s+2<=b and (a-s-2)%q==0 and s+2<=a: return p,'high'
    return
def solve(a,b,c,r):
    col=[]
    for q in range(1,min(c,2+max(a,b))+1):
        for x,y in [(a,b),(b,a)]:
            z=wider(x,y,r,q)
            if z:
                p,f=z
                col.append((q,p,f+('T' if x!=a else '')))
                break
    col.sort(key=lambda x:(x[1]/x[0],x[0]))
    for idx,(q,p,g) in enumerate(col):
        for u,v,f in col[idx:]:
            d=math.gcd(q,u)
            if c%d:continue
            m=(c//d)*pow(u//d,-1,q//d)%(q//d)
            n=(c-u*m)//q
            if n>=0 and n*p+m*v<=r:return (q,p,n,g,u,v,m,f)
def points():
    for a in range(13,25):
        for b in range(a,65):
            L=a+b-2; limit=(a-1)*(b-1)-1
            for d in range(L+3,3*b+1):
                R=a*b-d;t=min(limit,R*L//d)
                if not b<t or t+5<2*L or rank(a,b,t)!=R:continue
                if simple(a,b,t,R) or wide(a,t,b,R) or wide(b,t,a,R):continue
                if orient(a,b,t,R) or (3*R)%t==0 or (4*R)%t==0 or mosaic(a,b,t,R):continue
                lo=max(2*L-5,(R-1)*L//(d+1)+1)
                yield a,b,t,R,lo
if __name__=='__main__':
 n=m=0
 cnt=Counter()
 with open('work/pairs37.csv','w') as f:
    for a,b,t,R,lo in points():
        x=solve(a,b,t,R)
        if not x:continue
        n+=1;m+=t-lo+1
        cnt[x[3],x[7] if x[6] else '-']+=1
        print(a,b,t,R,lo,*x,sep=',',file=f)
 print(n,m,cnt.most_common(30))
