"""Exact arithmetic of the Laurent theorem and example family.
Prior bridge_repair.py is pinned in TARGETS.json; run from this directory.
"""
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'third-arrow-block-pencil-repair'))
from bridge_repair import bound,gate as old_gate

def params(b,c):
    r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r
    return r,p,q,u,v

def lower(u,p,v,q,S,m):
    assert S>=3 and m>=1 and (S-2)*u<p<=(S-1)*u and (S-2)*q<v<=(S-1)*q
    k=p-(S-2)*u;l=v-(S-2)*q
    d,h=divmod(u,k);e,j=divmod(q,l);H=k-h;J=l-j
    if d!=e or not h*J or not H*j:return min(u*v,p*q),0,(d,h,H,e,j,J)
    W=max(d+1,min(m,S*d)+1)
    R=max(bound(h,H,J,j,W),bound(j,J,H,h,W),bound(H,h,j,J,W),bound(J,j,h,H,W))
    return u*v-h*J+R,W,(d,h,H,e,j,J)

def laurent(b,c):
    r,p,q,u,v=params(b,c)
    for S in range(3,r//u-1):
        if not ((S-2)*u<p<=(S-1)*u and (S-2)*q<v<=(S-1)*q):continue
        m=r//u-S-1
        if m<1:continue
        rank,W,sh=lower(u,p,v,q,S,m)
        if u*v-rank<=r:return True,(S,m,rank,W,sh)
    return False,None

def family(D,m):
    A=8*D+3;B=3*D+1;R=2*A+B;N=A+2*B
    assert (B*m-1)%N==0 and m>=6
    b=(A+B)*m;c=R*(b+1)//N;r=R*m
    rr,p,q,u,v=params(b,c)
    assert rr==r and r*(b+c+1)==3*b*c and 5<=b<c<2*(b-1)
    assert 6*u<=r and 2*u<p<3*u and 2*q<v<3*q
    k=p-2*u;l=v-2*q;d,h=divmod(u,k);e,j=divmod(q,l);H=k-h;J=l-j
    assert d==e==1 and h==D*m and H==(D+1)*m
    assert J>j and j<=D*(J-j)
    assert 3*p>8*u and 3*(3*u-p)<u and 3*q-v>0
    assert (u-3*(3*u-p))*(3*q-v)>0
    assert D*m*(2*l-q)>r
    z,W,sh=lower(u,p,v,q,4,1);assert z==p*q,(D,m,z,p*q,sh)
    return b,c,r
if __name__=='__main__':
    C=Counter();N=int(sys.argv[1]) if len(sys.argv)>1 else 300
    for b in range(5,N+1):
        for c in range(b+1,2*b-2):
            r,p,q,u,v=params(b,c);a=old_gate(b,c);g,_=laurent(b,c)
            C['total']+=1;C['old']+=a;C['new']+=g;C['union']+=a or g;C['additional']+=g and not a
            C['d0_outside']+=not(a or g) and p>2*u and v>2*q
    print(dict(C))
    for D in range(1,101):
        B=3*D+1;N=14*D+5;m=pow(B,-1,N)
        if m<6:m+=N
        for t in range(30):family(D,m+t*N)
    print('PERFECT FAMILY 3000/3000')
