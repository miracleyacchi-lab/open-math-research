# Place alongside prior general-bridge-rank-and-symbolic-cross package in its original repo route.
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'general-bridge-rank-and-symbolic-cross'))
from bridge_improved import gates,lower,pack
def profile(b,c):
    old,ok,H0,r=gates(b,c)
    p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
    new=ext=False
    if k>0 and l>0:
        d,h=divmod(u,k);f,j=divmod(q,l);H=k-h;J=l-j
        if d==f and d>=1 and h and j:
            S=min(3*d+1,(2 if h<=H else 1)*(d+1))
            new=h*J-lower(h,H,J,j,S)<=r
            g=H//h
            S=d+1 if g==0 else (2*(d+1) if g==1 else 3*d+1+g)
            ext=h*J-pack(h,H,J,j,S)<=r
    return old or ok,new,ext,r
if __name__=='__main__':
    C=Counter();miss=[]
    for b in range(5,301):
        for c in range(b+1,2*b-2):
            old,new,ext,r=profile(b,c)
            C['total']+=1;C['old']+=old;C['intermediate']+=old or new;C['union']+=old or new or ext
            if r*(b+c+1)==3*b*c:C['perfect']+=1;C['perfect_miss']+=not(old or new or ext)
            if not(old or new or ext):miss.append((b,c,r))
    print(C,'miss',len(miss))
