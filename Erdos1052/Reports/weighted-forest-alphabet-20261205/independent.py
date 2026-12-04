"""Independent verification: only Python integers and Fraction, no numerical libraries."""
from fractions import Fraction as F
from pathlib import Path
import json
from math import prod, isqrt
Q=5005; D=10**12
P=(5,7,11,13)

# Alternate order/CRT definition of the state set, not a copy of the builder's scan.
from itertools import product
states=sorted(sum(r*(Q//p)*pow(Q//p,-1,p) for p,r in zip(P,rs))%Q
              for rs in product(range(1,5),range(1,6),range(1,10),range(1,12)))
assert len(states)==1980 and len(set(states))==1980

def verify(c):
    assert c['states']==states and c['scale']==D and c['H']==c['W']==60
    s=F(c['s']);sigma=F(c['sigma']);lam=F(c['lam']);x=F(c['x']);y=F(c['y']);delta=sigma-s
    assert delta>0 and x**s.denominator*2**s.numerator>=1 and (y/lam)**s.denominator*5**s.numerator>=1
    assert 0<x<1 and 0<y<1
    assert pow(2,60,Q)==1 and all(pow(5,60,p)==1 for p in P[1:])
    # Common-denominator integer sum for all geometric classes.
    a,b=x.numerator,x.denominator; k,l=y.numerator,y.denominator
    U=b**60-a**60; V=l**60-k**60
    g=[0]*Q
    for h in range(1,61):
        uh=a**h*b**(60-h)
        if h%2: g[pow(2,h,Q)]+=uh*V
        for w in range(1,61):
            if (h+w)%2: g[pow(2,h,Q)*pow(5,w,Q)%Q]+=uh*k**w*l**(60-w)
    weights={i:(D*n+U*V-1)//(U*V) for i,n in enumerate(g) if n}
    assert weights=={int(m):v for m,v in c['weights'].items()}
    vector=dict(zip(states,c['vector']));assert all(u>0 for u in vector.values())
    rho=F(c['contraction']);assert 0<rho<1
    edges=0;mx=F(0)
    for z,u in vector.items():
        dot=0
        for m,b in weights.items():
            z2=(m*z-1)%Q
            if z2 in vector:edges+=1;dot+=b*vector[z2]
        ratio=F(dot,D*u);assert ratio<=rho
        mx=max(mx,ratio)
    assert edges==c['edges'] and mx==F(c['actual_max_ratio'])
    f=x/(1-x)/(1-y);K=F(max(vector.values()),min(vector.values()))/(1-rho);G=1+f*K
    assert f==F(c['f']) and K==F(c['K']) and G==F(c['G'])
    d=c['d'];L0=c['L0'];bound=c['log2C']
    assert 2**d>=4*max(F(1),f)*G and L0>=((6*(d+1))/delta)**2
    assert bound>=(d+1)*(2*L0+8)+L0.bit_length()+3
    return {'sigma':str(sigma),'lambda':str(lam),'states':len(states),'edges':edges,'classes':len(weights),'max_ratio':str(mx),'log2C':bound}

# Validate actual complete descendant trees in a finite box. Not a proof of the analytic bound.
def local_test(B=100000):
    spf=list(range(B+2))
    for i in range(2,isqrt(B+1)+1):
        if spf[i]==i:
            for j in range(i*i,B+2,i):
                if spf[j]==j:spf[j]=i
    trees={};count=0;unary=0;exceptions=0;maximum=0
    for p in range(3,B+1,2):
        if p==5 or spf[p]!=p:continue
        t=p+1;h=w=0
        while t%2==0:t//=2;h+=1
        while t%5==0:t//=5;w+=1
        kids=[];ok=True
        while t>1:
            q=spf[t];t//=q
            if t%q==0 or q not in trees:ok=False;break
            kids.append(q)
        if not ok:continue
        S={p};leaves=[];H=h;W=w;Fprod=F(p+1,p)
        for q in kids:
            sq,lq,hq,wq,fq,_=trees[q]
            if S&sq:ok=False;break
            S|=sq;leaves+=lq;H+=hq;W+=wq;Fprod*=fq
        if not ok or Fprod>=2:continue
        if not kids:leaves=[(h,w)]
        assert len(leaves)==len(set(leaves))
        assert p*Fprod==2**H*5**W
        trees[p]=(S,leaves,H,W,Fprod,kids)
        bad=set()
        for q in S:
            _,_,_,_,_,child=trees[q]
            M=(q+1)//prod(child);hh=ww=0
            while M%2==0:M//=2;hh+=1
            while M%5==0:M//=5;ww+=1
            assert M==1
            if (hh+ww)%2==0 or q%5==0 or any(q%j in (0,j-1) for j in (7,11,13)):bad.add(q)
        assert len(bad)<=9
        maximum=max(maximum,len(bad));exceptions+=len(bad)
        for q in S:
            child=trees[q][-1]
            if len(child)==1 and q not in bad and child[0] not in bad:
                u=child[0];m=(q+1)//u
                assert u%Q in state_set and q%Q in state_set and (m*u-1)%Q==q%Q
                unary+=1
        count+=1
    return {'box':B,'local_trees':count,'regular_edges_over_trees':unary,'bad_occurrences':exceptions,'max_bad':maximum}

state_set=set(states)
if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('certificate.json').read_text())
    print(json.dumps({'certificates':[verify(c) for c in data],'local_test':local_test()},sort_keys=True,indent=2))
