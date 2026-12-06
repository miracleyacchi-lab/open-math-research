from math import gcd,lcm
from collections import Counter
from functools import lru_cache
from time import perf_counter

def cd(x,y): return -(-x//y)

def params(a,b,d):
    S=a+b-2; D=S+d; r=a*b-D; L,e=divmod(D,d);u=min(a-3,b-d-1)
    if not(4<=a<=b and 2<=d<=b-2 and 0<e<d and r>=b):return None
    if L+1>b:return None
    qmax=min((d-e)//e,(b-L-1)//L) if L*u>=e else 0
    B=tuple(min(u*i+j*min(L,(D-(d+u)*i)//d) for i in range(L+1) if (d+u)*i<D) for j in range(1,d-e+1))
    return S,D,r,L,e,u,qmax,B

# Positive excess test; supports underdetermined subrectangles as well.
def admissible(F,W,h,e,v,B,x,up_col=None,up_row=None):
    base=max(0,F*h-W*e)
    if x<=base:return True
    p=cd(x,F); t=cd(W*e-F*h+x,W)
    if up_col is not None:p=max(p,x-up_col)
    if up_row is not None:t=max(t,e+x-up_row)
    if p>h or t>e:return False
    return all(j*(h-p)>=v*max(0,t+B[j-1]-e) for j in range(1,p+1))

def cap(F,W,h,e,V,B,up_col=None,up_row=None,corner_lower=None):
    if F==0 or h==0:return 0
    if W==0:return F*h
    lo=max(0,F*h-W*e);hi=F*h
    if up_col is not None:hi=min(hi,up_col+h)
    if up_row is not None:hi=min(hi,up_row)
    if corner_lower is not None:hi=min(hi,up_col+up_row-corner_lower)
    assert hi>=lo,(F,W,h,e,lo,hi)
    v=min(W,V)
    while lo<hi:
        x=(lo+hi+1)//2
        if admissible(F,W,h,e,v,B,x,up_col,up_row):lo=x
        else:hi=x-1
    return lo

def prefix_cap(F,W,h,e,V,B,depth=3):
    if not F or not W or not h:return max(0,F*h-W*e)
    fs=max(0,F-depth); ws=max(0,W-depth); U={}
    for i in range(fs,F+1):
        for j in range(ws,W+1):
            c=U.get((i-1,j));row=U.get((i,j-1))
            cr=max(0,(i-1)*h-(j-1)*e) if c is not None and row is not None else None
            U[i,j]=cap(i,j,h,e,V,B,c,row,cr)
    return U[F,W]

def main(a_max=18,b_max=45,depth=3):
    cnt=Counter(); examples=[]; perf=[]; small=[]; direct=[]; t0=perf_counter()
    for a in range(4,a_max+1):
      for b in range(a,b_max+1):
       for d in range(2,b-1):
        z=params(a,b,d)
        if z is None:continue
        S,D,r,L,e,u,qmax,B=z
        lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
        for c in range(lo,hi+1):
            k=r-c;f=r-k*L
            if f<=0:continue
            G=lcm(gcd(r,a),gcd(r,b),gcd(r,c))
            cnt['eligible']+=1
            old=[]; ls=[]
            for Q in range(qmax+1):
                h=d-e-Q*e;w=k-f*(Q+1);V=(b-L-1)//L-Q
                assert w*e>=f*h
                U=cap(f,w,h,e,V,B)
                old.append(U);ls.append((Q,h,w,V))
            best=min(old)
            if best<G:
                cnt['previous_zero']+=1;continue
            C=best;choice=None
            for (Q,h,w,V),U in zip(ls,old):
                # A weaker original cap can still give a stronger prefix cap.
                Vnew=prefix_cap(f,w,h,e,V,B,depth)
                assert Vnew<=U
                if Vnew<C:C=Vnew;choice=Q,h,w,V,U
                if C<G:break
            if C<best:cnt['improved']+=1
            if C<G:
                cnt['extra']+=1;cnt['perfect']+=int(r*S==c*D);cnt['direct']+=int(C==0)
                row=(a,b,c,r,d,L,e,u,f,G,best,C,choice)
                if len(examples)<25:examples.append(row)
                if r*S==c*D and len(perf)<15:perf.append(row)
                if C==0 and len(direct)<15:direct.append(row)
                if r*d<=1200 and len(small)<30:small.append(row)
      print('a',a,'count',dict(cnt),'seconds',round(perf_counter()-t0,2),flush=True)
    print('FINAL',dict(cnt));print('examples',examples);print('perfect',perf);print('direct',direct);print('small',small)
if __name__=='__main__':
    import sys
    main(*map(int,sys.argv[1:]))
