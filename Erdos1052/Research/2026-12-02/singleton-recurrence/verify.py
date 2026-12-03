"""Independent checks: direct prime-label search, no imports from generator."""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod,isqrt,lcm
from bisect import bisect_left,bisect_right
from collections import deque
from pathlib import Path
import json

def is_prime(n):
    if n<=3:return n>=2
    if n%2==0 or n%3==0:return False
    d=5
    while d*d<=n:
        if n%d==0 or n%(d+2)==0:return False
        d+=6
    return True

def split(n):
    q=n
    for p in (2,5):
        while q%p==0:q//=p
    return n//q,q

def invprod(seq):return prod((F(x,x+1) for x in seq),start=F(1))

def tails(m):return F(10*(m+1)**2+16*(m+1)+24,1<<m)

def verify_models():
    counts={'forests':0,'prime_forests':0,'nondegenerate_sums':0,'positive_error_checks':0,'denominator_checks':0,'tail_checks':0,'bounded_gap_tail_checks':0}
    for row in json.loads(Path('controls.json').read_text()):
        p=row['p'];vs={x:(M,tuple(C)) for x,M,C in row['vertices']};allv=sorted(vs);R=set();root_at={};N=1
        for x in allv:
            M,C=vs[x];assert x+1==M*prod(C) and len(C)==len(set(C)) and set(C)<=R and M%2==0 and split(M)[1]==1
            if row['kind']=='prime':
                assert is_prime(x) and x not in (2,5) and split(x+1)==(M,prod(C))
            R-=set(C);R.add(x);root_at[x]=frozenset(R)
        assert root_at[p]=={p}
        pre=[x for x in allv if x<=p];N=prod(vs[x][0] for x in pre);assert invprod(pre)==F(p,N)
        T=1/invprod(allv);A=T.numerator;B=T.denominator;V=B*N;r=A*p-V
        mid=[x for x in allv if p<x<=p*p];K=len(mid);assert any(x>p*p for x in allv)
        # Track normalized scale for each vertex; derive deficits from final path endpoints.
        scales={p:(p,1)};term_den=[];old_terms=[];leaf_terms=[]
        for x in mid:
            m,c=vs[x];assert len(c)<=1
            if c:
                root,s=scales[c[0]];scales[x]=root,s*m
            else:scales[x]=x,m
            root,s=scales[x];term_den.append(s);(old_terms if root==p else leaf_terms).append(F(A if root==p else V,s))
        active=root_at[max(mid,default=p)];old=[x for x in active if scales[x][0]==p];assert len(old)==1
        x=old[0];s0=p-F(x,scales[x][1]);us=[1-F(x,scales[x][1]) for x in active if x!=old[0]]
        assert sum(old_terms,F(0))==A*s0 and sum(leaf_terms,F(0))==V*sum(us,F(0))
        terms=old_terms+leaf_terms;assert len(terms)==K
        # All signed nonempty subsums: only one positive summand r.
        assert r>sum(terms,F(0)) and all(t>0 for t in terms);counts['nondegenerate_sums']+=1
        d=lcm(*term_den) if term_den else 1;assert d<=4*p**4 and all(s<=2*p*p for s in term_den)
        counts['denominator_checks']+=1
        J=prod((1-u for u in us),start=F(1));Fh=1/invprod([x for x in allv if x<=p*p]);assert Fh==F(N)/(p-s0)/J
        Z=A*(p-s0)*J-V;L=r-sum(terms,F(0));assert Z>0 and L>0
        assert L*J==Z+V*(1-J*(1+sum(us,F(0))))
        high=[x for x in allv if x>p*p];assert Z<=A*p*sum((F(1,x) for x in high),F(0))
        if p>=4*max(1,K):
            assert L<=2*Z+F(8*A*K*K,p);counts['positive_error_checks']+=1
        if row['kind']=='prime':
            counts['prime_forests']+=1
            for m in range(1,33):
                assert sum((F(1,x) for x in allv if x>2**m),F(0))<=tails(m);counts['tail_checks']+=1
            for b in (3,7,19,127):
                high=[x for x in allv if x>b];bad=run=0
                for x in high:
                    run=run+1 if sum(y>b for y in root_at[x])>1 else 0;bad=max(bad,run)
                k=bad+1
                for x in high:
                    assert sum((F(1,y) for y in high if y>=x),F(0))<=F(3*k,x-1)
                    counts['bounded_gap_tail_checks']+=1
        counts['forests']+=1
    return counts

def max_bad(parents,chosen,B):
    R=set();m=run=0
    for v in sorted(chosen):
        R={x for x in R if parents[x]!=v}|{v}
        if v>B:
            run=run+1 if sum(x>B for x in R)>1 else 0;m=max(m,run)
    return m

def inheritance():
    cases=0;forests=0
    for n in range(1,7):
        for pa in product(*(tuple(range(i+1,n))+(None,) for i in range(n))):
            comp={}
            for i in range(n):
                x=i
                while pa[x] is not None:x=pa[x]
                comp.setdefault(x,set()).add(i)
            groups=list(comp.values());allv=set(range(n));forests+=1
            for b in range(-1,n):
                full=max_bad(pa,allv,b)
                for k in range(len(groups)+1):
                    for S in combinations(groups,k):
                        keep=set().union(*S);assert max_bad(pa,keep,b)<=full;cases+=1
    # An actual forest admitted at K=2 but not K=1.
    assert all(is_prime(p) for p in (7,19,1063)) and 1064==8*7*19
    assert F(1)/invprod([7,19,1063])==F(1280,1063)
    assert max_bad((2,2,None),{0,1,2},-1)==1
    return {'abstract_forests':forests,'complete_component_restrictions':cases,'strict_generalization_example':[7,19,1063]}

def sieve(n):
    s=bytearray(b'\x01')*(n+1);s[:2]=b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p:n+1:p]=b'\x00'*(((n-p*p)//p)+1)
    return [i for i,x in enumerate(s) if x and i not in (2,5)]

def verify_gap():
    records=json.loads(Path('gap_verification.json').read_text())['cases'];P=sieve(10**7);rows=[]
    for r in records:
        if r['status']!='CLOSED':continue
        B,K,T=r['B'],r['K'],F(r['T']);low=[x for x in P if x<=B];states=[(1,F(1))]
        for q in low:
            d=split(q+1)[1];more=[]
            for R,f in states:
                if R%d==0 and f*F(q+1,q)<T:more.append((R//d*q,f*F(q+1,q)))
            states+=more
        assert len(states)==r['initial']
        work=deque((B,R,f,0) for R,f in states);nodes=edges=0;mingap=T;maxseen=0
        while work:
            lo,R,f,bad=work.popleft();nodes+=1;g=T-f;mingap=min(mingap,g);maxseen=max(lo,maxseen)
            bound=(1+6*K*T/g).__floor__();assert bound<=10**7
            for q in P[bisect_right(P,lo):bisect_right(P,bound)]:
                D=split(q+1)[1]
                if R%D:continue
                newR=R//D*q;nf=f*F(q+1,q)
                if nf>=T:continue
                # Root product is squarefree; count its prime factors > B independently.
                z=newR
                for p in low:
                    if z%p==0:z//=p
                nb=0 if z==1 or is_prime(z) else bad+1
                if nb>=K:continue
                work.append((q,newR,nf,nb));edges+=1
        assert nodes==r['nodes'] and edges==r['edges'] and maxseen==r['max_seen'] and mingap==F(r['min_gap'])
        if T==2:
            a=r['a_cap_e_ge_41']+1;d=mingap/2
            assert 2*(F(1,2**a)+F(1,5**41)+F(1,2**a*5**41))<d
        rows.append({'B':B,'K':K,'T':str(T),'nodes':nodes,'edges':edges,'delta':str(mingap/2)})
    return rows

def main():
    print(json.dumps({'status':'ALL_INDEPENDENT_CONTROLS_ACCEPTED','models':verify_models(),'inheritance':inheritance(),'closed_gap_rows':verify_gap()},indent=2))
if __name__=='__main__':main()
