from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from math import prod, gcd, isqrt
import json
import sympy as sp

cnt=Counter()
@lru_cache(None)
def fac(n): return {int(p):int(k) for p,k in sp.factorint(n).items()}
def val(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k
@lru_cache(None)
def ds(n): return [int(d) for d in sp.divisors(n)]
def mu(n): return int(sp.mobius(n))
def phi(n): return int(sp.totient(n))
def ceildiv(a,b): return -(-a//b)
def normalized(R,beta,m):
    return prod((F(beta**(m*d)+1,beta**(m*d))**mu(R//d) for d in ds(R)),start=F(1))

# Exact Mobius normalization, sign and forbidden odd ceilings of hypothetical D=1.
Rs=sorted({prod(c) for k in range(5) for c in combinations([3,5,7,11,13],k)})
for R in Rs:
    for beta in (2,5):
        for m in range(1,9):
            f=normalized(R,beta,m); x=F(1,beta**m); d=m*phi(R); Q=f*beta**d
            assert Q.denominator==1; Q=int(Q)
            assert F(1,2)<f<2 and abs(f-1)<2*x and ((f>1)==(mu(R)==1))
            cnt['normalization']+=1
            if d<=200:
                assert Q==int(sp.cyclotomic_poly(2*R,sp.Symbol('z')).subs(sp.Symbol('z'),beta**m))
                cnt['cyclotomic_identity']+=1
            if beta!=2 or m==1 or (m==2 and R==3):continue
            H=d+(mu(R)==1)
            if mu(R)==1:
                t=3 if m==2 else 4; y=ceildiv(Q,2**(H-t)); assert y==(5 if m==2 else 9)
                cnt['positive_pure_obstruction']+=1
            elif m%2:
                t=m+1; y=ceildiv(Q,2**(H-t)); assert y==2**(m+1)-1 and y%(2**((m+1)//2)-1)==0 and y>2**((m+1)//2)-1
                cnt['odd_m_pure_obstruction']+=1
            elif len(fac(R))>=2:
                r=min(fac(R)); s=sorted(fac(R))[1]; fr=normalized(r,2,m)
                assert 0<f-fr<2*x**s
                t=m*(r-1)+1; assert t<=H; y=ceildiv(Q,2**(H-t)); qr=(2**(m*r)+1)//(2**m+1)
                assert y==2*qr+1 and y%3==0 and y>3
                cnt['even_composite_R_pure_obstruction']+=1
            else:
                if m==2:
                    t=8; y=ceildiv(Q,2**(H-t)); assert R>=5 and y==205
                elif m%5==0:
                    t=2*m; y=ceildiv(Q,2**(H-t)); z=2**(m//5); g=z*z-z+1
                    assert 1<g<y and y%g==0
                else:
                    if m>=10:
                        j=next(j for j in range(10) if (1+2**(j+1)*(2**m-1))%11==0); t=m+j+1
                    else:
                        t={4:7,6:8,8:9}[m]
                    y=ceildiv(Q,2**(H-t)); assert y==2**t-2**(t-m)+1 and not sp.isprime(y)
                cnt['prime_R_pure_obstruction']+=1
# Broader range of prime-R controls incl modulo 11 and factorization by 5.
for R in (3,5,7,11,13):
    for m in range(10,101,2):
        Q=(2**(m*R)+1)//(2**m+1); H=m*(R-1)
        if m%5==0:
            y=ceildiv(Q,2**(H-2*m)); z=2**(m//5); g=z*z-z+1; assert 1<g<y and y%g==0
        else:
            j=next(j for j in range(10) if (1+2**(j+1)*(2**m-1))%11==0); t=m+j+1
            y=ceildiv(Q,2**(H-t)); assert y==1+2**(j+1)*(2**m-1) and y>11 and y%11==0
        cnt['large_even_prime_R_obstruction']+=1

# Pure word characterization: labels may be composite in these algebraic controls.
for hs in product(range(1,5),repeat=4):
    p=1; ps=[]
    for h in reversed(hs):p=2**h*p-1;ps.append(p)
    ps.reverse(); H=sum(hs); prefix=[sum(hs[:i]) for i in range(len(hs))]; Q=ps[0]
    assert Q==2**H-sum(2**i for i in prefix)
    for t in range(1,H+1):
        y=ceildiv(Q,2**(H-t)); u=H-t
        assert (y%2==1)==(u in prefix)
        if u in prefix:assert y==ps[prefix.index(u)]
        cnt['pure_word_bits']+=1
# Period traps (no unproved assumption about actual large forests).
for D in range(3,400,2):
    k=D.bit_length(); delta=2*D-2**k; j=1
    while 2**j*delta<=D:j+=1
    s=k+j; R=2**(j+1)-1; assert ceildiv(2**s,D)==R and 3<=R<2*D
    mod=D*R; period=int(sp.n_order(2,mod)); assert period<2*D**2
    for i in (1,2,3):
        v=s+i*period; xmod=pow(2,v,mod); rem=(-xmod)%D
        assert (xmod+rem)%mod==0 and rem%2==1 and v>mod.bit_length()
        cnt['binary_period_traps']+=1

@lru_cache(None)
def tree(p):
    par={};ch={}
    def visit(v,parent):
        if v in par:raise ValueError('repeated label')
        par[v]=parent; ff=fac(v+1); cs=tuple(sorted(q for q in ff if q not in (2,5)))
        if any(ff[q]!=1 for q in cs):raise ValueError('repeated child')
        ch[v]=cs
        for q in cs:visit(q,v)
    visit(p,None);return par,ch

def abundance(S):return prod((F(p+1,p) for p in S),start=F(1))
def check(beta,R,m,Q,roots):
    gamma=7-beta;d=m*phi(R); f=F(Q,beta**d); par={};ch={}
    for root in roots:
        pp,cc=tree(root)
        if set(pp)&set(par):return
        par.update(pp);ch.update(cc)
    S=set(par)
    if not S or abundance(S)>=2 or len(S)>22:return
    Cq=Q//prod(roots); assert Cq*prod(roots)==Q
    own={p:val(p+1,beta) for p in S}; cross={p:val(p+1,gamma) for p in S}
    paths=[]
    for leaf in S:
        if ch[leaf]:continue
        path=[];p=leaf
        while p is not None:path.append(p);p=par[p]
        paths.append(path[::-1])
    for P in paths:
        C=Q//P[0];D=C;H=0;A=1;B=0;rows=[]
        for i,p in enumerate(P):
            nxt=P[i+1] if i+1<len(P) else 1
            h=own[p];w=cross[p];J=prod(q for q in ch[p] if q!=nxt)
            assert p+1==beta**h*gamma**w*J*nxt and P[0]==A*p-B
            rows.append((p,h,H,D))
            for j in range(h):
                v=d-H-j
                if not 1<=v<=m-1:continue
                y=p if j==0 else (p+1)//beta**j
                expected=ceildiv(beta**v,D) if f<1 else beta**v//D+1
                assert y==expected
                if j==0:assert sp.isprime(y) and y not in (2,5)
                else:assert y%2==0
                cnt['actual_low_ceiling_positions']+=1
            B+=A; A*=beta**h*gamma**w*J;H+=h;D*=gamma**w*J
        O=S-set(P); H_O=sum(own[p] for p in O);W=sum(cross.values())
        assert D*beta**H==Q*abundance(P)
        assert D*abundance(O)==Cq*beta**H_O*gamma**W
        if beta==2:
            assert m<=4*D**2
            if D==1:assert m==1 or (m,R)==(2,3);cnt['local_D1_paths']+=1
        else:
            # For these fixtures the integer floor of log2 D already suffices.
            assert 4*m<=(D.bit_length()-1+4)**2
            cnt['five_integer_floor_stronger_checks']+=1
        cnt['local_paths']+=1
        cnt['local_rows']+=len(P)
    cnt['local_forests']+=1

for beta in (2,5):
    for R in (1,3,5,7,11,13,15,21,33,35,105):
        for m in range(1,13):
            if m*phi(R)>44/(1 if beta==2 else 2.4):continue
            Q=int(normalized(R,beta,m)*beta**(m*phi(R)));cnt['local_packet_inputs']+=1
            roots=[]
            for p,k in fac(Q).items():
                if p in (2,5) or k!=1:continue
                try:tree(p)
                except ValueError:continue
                roots.append(p)
            if len(roots)>9:continue
            for k in range(1,len(roots)+1):
                for sub in combinations(roots,k):check(beta,R,m,Q,sub)

# Independent arithmetic controls for five-row block accounting and scaling.
for D in range(2,301):
    if D%5==0:continue
    for beta in (2,5):
        if gcd(D,beta)!=1:continue
        for v in range(1,21):
            y=ceildiv(beta**v,D);r=D*y-beta**v;assert 1<=r<D
            if beta==5 and v>=2 and y==5*ceildiv(5**(v-1),D):
                assert r==5*(D*ceildiv(5**(v-1),D)-5**(v-1));cnt['five_remainder_scaling']+=1
            cnt['remainder_checks']+=1
# Tensor formula via exact integer symbolic radical coefficients.
for js in [(1,1,1),(2,1,2),(3,2,2),(4,1,1),(0,3,2)]:
    qs=(3,5,7)
    for ks in product(*(range(j+1) for j in js)):
        axes=[[k]+list(range(k,j)) for j,k in zip(js,ks)]
        G=prod(len(a) for a in axes); exps=list(product(*axes));assert len(exps)==G
        for i,a in enumerate(axes):assert sum(e[i] for e in exps)==G//len(a)*sum(a)
        # Factorized product of sqrt(m) in multiquadratic basis.
        def addrad(dst,n,c):
            ff=fac(n);r=prod(q for q,k in ff.items() if k%2);s=prod(q**(k//2) for q,k in ff.items());dst[r]+=c*s
        lhs=Counter();rhs=Counter({1:1})
        for e in exps:addrad(lhs,prod(q**k for q,k in zip(qs,e)),1)
        for q,axis in zip(qs,axes):
            nex=Counter()
            for r,c in rhs.items():
                for k in axis:addrad(nex,r*q**k,c)
            rhs=nex
        assert lhs==rhs;cnt['tensor_profiles']+=1
# Known exact balances and every grouped partition of their actual exponents.
for a,e in ((2,1),(6,1),(18,4)):
    P=set(); sources=[]
    for beta,n in ((2,a),(5,e)):
        ordinary=[p for p in fac(beta**n+1) if p not in (2,5)]
        S=set()
        for p in ordinary:
            pp,_=tree(p);assert not set(pp)&(S|P);S.update(pp)
        P.update(S);sources.append(S)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    X=val(2**a+1,5)+sum(val(p+1,5) for p in sources[0]);Y=sum(val(p+1,2) for p in sources[1]);assert 2**Y<5**X<2**(Y+1)
    for beta,n,globalW in ((2,a,X),(5,e,Y+1)):
        gamma=7-beta;b=2**val(n,2);u=n//b;axes=sorted(fac(u).items())
        for ks in product(*(range(j+1) for q,j in axes)):
            groups=[]
            for cell in product(*([(-1,k)]+[(i,i-1) for i in range(k+1,j+1)] for (q,j),k in zip(axes,ks))):
                m=b*prod(q**offset for (q,j),(tag,offset) in zip(axes,cell));R=prod(q for (q,j),(tag,offset) in zip(axes,cell) if tag!=-1)
                Q=int(normalized(R,beta,m)*beta**(m*phi(R)));groups.append((m,Q))
            assert prod(Q for m,Q in groups)==beta**n+1
            used=set();sumW=0;sumResidual=0
            for m,Q in groups:
                roots=[p for p in fac(Q) if p not in (2,5)];S=set();pathHs=[]
                for p in roots:
                    pp,cc=tree(p);assert not set(pp)&(used|S);S.update(pp)
                    def height(v):return val(v+1,beta)+max((height(q) for q in cc[v]),default=0)
                    pathHs.append(height(p))
                used.update(S);H=sum(val(p+1,beta) for p in S);W=val(Q,gamma)+sum(val(p+1,gamma) for p in S);res=H-max(pathHs,default=0)
                assert Q*abundance(S)==beta**H*gamma**W
                Dmax=beta**res*gamma**W;sumW+=W;sumResidual+=res
                if beta==2:assert m<=4*Dmax**2
                else:assert 4*m<=(Dmax.bit_length()-1+4)**2
                cnt['actual_group_budgets']+=1
            assert sumW==globalW;cnt['actual_tensor_partitions']+=1
    cnt['known_exact_balances']+=1
print(json.dumps({'status':'PASS','counts':dict(sorted(cnt.items())),'scope':'exact Mobius, forced odd ceilings, local genuine trees, finite arithmetic and tensor controls; not actual H2 solutions or proof by tests'},indent=2,sort_keys=True))
