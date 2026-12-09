from fractions import Fraction as F
from itertools import product, combinations
from math import prod, gcd, lcm
from random import Random
from sympy import factorint
from functools import lru_cache

# Independently reproduce the newly arrived pure-quotient finite certificate.
L=(3,5,7,11,13); P=prod(L); M=lcm(P,*(q-1 for q in L)); B=256

def opts(m,t):
    if gcd(m+t,P)>1 or gcd(pow(2,m+t,P)-1,P)>1:return set()
    a=set(); stack=[(t,1,1<<(8-t))]
    while stack:
        z,c,v=stack.pop(); a.add(v)
        for h in range(1,9-z,2):
            j=z+h; d=c*(1<<h)+1
            if gcd(pow(2,m+j,P)-d,P)==1:stack.append((j,d,v+(1<<(8-j))))
    return a

def replay():
    total=eligible=best=0
    for m in range(0,M,4):
        if m%3!=1 or m%5 not in (0,2,3):continue
        total+=1; a=opts(m+M,1)
        if not a:continue
        eligible+=1
        for t in (3,5,7):
            a={x+y for x in a for y in opts(m+M,t)|{0} if x+y<B}
        if a:best=max(best,max(a))
    assert (M,total,eligible,best)==(60060,3003,2160,250)
    x=F(1,2**20)
    assert x*(1-F(1,384))/(1-x)+x*x < x*(1-x)
    print('parallel_certificate',M,total,eligible,best,'PASS')

# Exact arithmetic verification of the centered alternating residues.
def val(n,p):
    n=abs(n); assert n
    k=0
    while n%p==0:n//=p;k+=1
    return k

def residue(b,m,t,T):
    k=min(t-1,(T-1)//m)
    R=sum((-b**m)**i for i in range(k+1))
    return k,R

def verify_residues():
    count=shift=sign=parity=direct=0
    for b,m,t in product((2,5),range(1,19),range(3,20,2)):
        g=7-b; Q=(b**(m*t)+1)//(b**m+1);c=val(Q,g)
        for T in range(1,m*(t-1)+5):
            k,R=residue(b,m,t,T); modulus=b**T
            assert (Q-R)%modulus==0
            assert 2*abs(R)<=modulus
            assert b*abs(R)>=(b-1)*b**(k*m)
            count+=1
            for j in (-3,-2,-1,0,1,2,3):
                Z=R+j*modulus
                if j:assert b*abs(Z)>=(b-1)*modulus;shift+=1
                if Z==0 or Z%g**c or (b==5 and Z%2==0):continue
                neg=Z<0
                force=(neg!=(R<0)) or (b==5 and k%2==1) or (R%g**c!=0)
                if force:assert Z!=R and b*abs(Z)>=(b-1)*modulus
                sign+=neg!=(R<0); parity+=b==5 and k%2==1;direct+=R%g**c!=0
    print('residue_profiles',count,'noncentral_shifts',shift,'sign_forcing',sign,'parity_forcing',parity,'direct_factor_forcing',direct)

# Forest mechanics: arbitrary shapes and multipliers, not necessarily prime.
# Each node (h,w,children), labels determined recursively. Negative paths,
# congruence, exact norm; use independently computed full products.
def audit(b,rows,roots,cuts,c=0,quotient=None):
    g=7-b; ids=range(len(rows)); vals={}; anc={}; desc={}; smooth={}
    def calc(i,s):
        h,w,cs=rows[i];anc[i]=s; d={i}; z=b**h*g**w
        for j in cs:
            z*=calc(j,s+h);d|=desc[j]
        vals[i]=z-1;desc[i]=d;smooth[i]=b**h*g**w
        return vals[i]
    Q=g**c*prod(calc(i,0) for i in roots)
    U=set().union(*(desc[i] for i in cuts)) if cuts else set()
    assert sum(len(desc[i]) for i in cuts)==len(U)
    V=set(ids)-U
    def trunc(i):
        if i in cuts:return cuts[i]
        return smooth[i]*prod(trunc(j) for j in rows[i][2])-1
    R=g**c*prod(trunc(i) for i in roots)
    assert R and (R<0)==(sum(s<0 for s in cuts.values())%2==1)
    rn=sum(s<0 for s in cuts.values()); MV=g**c*prod(smooth[i] for i in V)
    assert abs(R)<=MV*2**rn
    T=min(anc[i]+val(vals[i]-s,b) for i,s in cuts.items()) if cuts else 0
    if T:assert (Q-R)%b**T==0
    if quotient is None or not T:return T,False
    m,t=quotient; D=(t-1)*m
    assert Q==(b**(m*t)+1)//(b**m+1)
    total=g**c*prod(smooth.values());assert total<2*b**D
    k,r=residue(b,m,t,T)
    force=(rn%2!=k%2) or (b==5 and k%2) or (r%g**c!=0)
    ell=T if force else k*m
    HU=sum(rows[i][0] for i in U);WU=sum(rows[i][1] for i in U)
    assert b*abs(R)>=(b-1)*b**ell
    assert (b-1)*b**(ell+HU)*g**WU < b*2**(rn+1)*b**D
    if b==5:
        assert WU>=rn
        assert ell+HU<=D
        if rn%2:assert ell==T
    if b==2 and c==0 and all(w==0 for h,w,cs in rows) and m>=2:
        assert total==2**D
        assert ell+HU<=D+rn
    return T,True

@lru_cache(None)
def factors(n):return tuple((int(p),int(k)) for p,k in factorint(n).items())

def actual(b,m,t):
    g=7-b;Q=(b**(m*t)+1)//(b**m+1);c=val(Q,g);rows=[];used=set();roots=[];bad=False
    def add(p):
        nonlocal bad
        if p in used:bad=True;return -1
        used.add(p);i=len(rows);rows.append(None);cs=[]
        for q,k in factors(p+1):
            if q in (2,5):continue
            if k!=1:bad=True;return i
            j=add(q)
            if bad:return i
            cs.append(j)
        rows[i]=(val(p+1,b),val(p+1,g),cs);return i
    for p,k in factors(Q):
        if p in (2,5):continue
        if k!=1:return None
        roots.append(add(p))
        if bad:return None
    if prod(b**h*g**w for h,w,cs in rows)*g**c>=2*Q:return None
    return rows,roots,c

def check_forests():
    rng=Random(1052);total=synthetic=posprec=quotients=actualcuts=strong=0
    for b in (2,5):
        for n in range(1,22):
            for it in range(30):
                rows=[];children=[[] for _ in range(n)];roots=[]
                for i in range(n):
                    if i==0 or rng.randrange(4)==0:roots.append(i)
                    else:children[rng.randrange(i)].append(i)
                for cs in children:
                    h=rng.randint(1,7) if b==2 else rng.randint(0,5)
                    w=rng.randint(0,5) if b==2 else rng.randint(1,7)
                    if not cs and b**h*(7-b)**w==2:
                        if b==2:h+=1
                        else:w+=1
                    rows.append((h,w,cs))
                def cut(i):
                    if rng.randrange(4)==0:return {i:rng.choice([-1,1])}
                    out={}
                    for j in children[i]:out.update(cut(j))
                    return out
                C={}
                for i in roots:C.update(cut(i))
                if not C:continue
                T,_=audit(b,rows,roots,C);synthetic+=1;posprec+=T>0
    # Small true quotient forests only, not necessarily embedded in E.
    for b,m,t in product((2,5),range(1,8),(3,5,7)):
        if m*t>28:continue
        data=actual(b,m,t)
        if data is None:continue
        rows,roots,c=data;quotients+=1
        if len(rows)>15:continue
        def cuts(i):
            ans=[{i:-1},{i:1}]
            for p in product(*(cuts(j) for j in rows[i][2])):
                a={}
                for q in p:a.update(q)
                ans.append(a)
            return ans
        for choices in product(*(cuts(i) for i in roots)):
            C={}
            for q in choices:C.update(q)
            if not C:continue
            T,ok=audit(b,rows,roots,C,c,(m,t));actualcuts+=1;strong+=ok
    print('synthetic_cut_checks',synthetic,'positive_precision',posprec,'admissible_small_quotients',quotients,'actual_cut_checks',actualcuts,'positive_precision_quotient_inequalities',strong)

if __name__=='__main__':
    replay();verify_residues();check_forests();print('PASS')
