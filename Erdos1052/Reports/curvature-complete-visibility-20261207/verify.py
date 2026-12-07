"""Finite certificate for a universal pure-forest joint derivative gap.
No enumeration of H2 solutions or assumed bound on its exponents.
Uses only exact Python integer/Fraction arithmetic and trial division.
"""
from fractions import Fraction as F
from math import isqrt
from heapq import heappush, heappop
from functools import lru_cache
import json
from pathlib import Path

M = 30
R = 1 << M
SCALE = 10**18
MARGIN = F(1, 1 << 20)
TAIL = F(M*M+5*M+6, R)

# Complete trial division through sqrt(R) (ordinary integer Eratosthenes sieve).
lim = isqrt(R)
sieve = bytearray(b'\x01')*(lim+1)
sieve[:2] = b'\x00\x00'
for x in range(2,isqrt(lim)+1):
    if sieve[x]:
        sieve[x*x:lim+1:x] = b'\x00'*((lim-x*x)//x+1)
small_primes = [x for x in range(2,lim+1) if sieve[x]]
@lru_cache(None)
def is_prime(n):
    if n<2: return False
    for q in small_primes:
        if q*q>n: return True
        if n%q==0: return n==q
    assert n<=R
    return True


def generate(allow_three):
    # Every child must be smaller than the parent. Generate parents when the
    # largest child is first inserted into the priority queue's settled list.
    records = {}
    labels = []
    heap = []
    tested = 0
    def candidates(product, children):
        nonlocal tested
        # If 3 does not divide product, p+1=2 (mod 3) is necessary except
        # for p=3. If the direct child 3 is present, both parities are possible.
        if product%3==0:
            h, step = 1,1
        else:
            h, step = (1 if product%3==1 else 2),2
        while (p:=(product<<h)-1)<=R:
            tested += 1
            if p not in (3,5) and is_prime(p):
                heappush(heap,(p,h,tuple(sorted(children))))
            h += step
    def extend(product, mask, children, limit):
        candidates(product,children)
        for j in range(limit):
            q = labels[j]
            if 2*product*q-1>R: break
            if not records[q]['mask']&mask:
                extend(product*q,mask|records[q]['mask'],children+[q],j)
    candidates(1,[])
    if allow_three: heappush(heap,(3,2,()))
    while heap:
        p,h,children=heappop(heap)
        assert p not in records
        assert all(q<p for q in children)
        product=1; mask=0; H=h; C=F(0)
        for q in children:
            r=records[q]
            assert not mask&r['mask']
            mask |= r['mask']; product *= q; H += r['H']; C += r['Z']
        assert 2**h*product==p+1
        Z=C+(H+C)/p
        assert (p*Z).denominator==1
        records[p]={'mask':mask|(1<<len(records)), 'H':H,'Z':Z,'children':children}
        extend(p,records[p]['mask'],[p],len(labels)); labels.append(p)
    assert labels==sorted(labels)
    return records,tested


def independent_small_check(records,allow_three,limit=1<<18):
    # Separate SPF enumeration: for each prime factor p+1 rather than construct.
    spf=list(range(limit+2))
    for p in range(2,isqrt(limit+1)+1):
        if spf[p]==p:
            for q in range(p*p,limit+2,p):
                if spf[q]==q: spf[q]=p
    r={}
    for p in range(3,limit+1,2):
        if spf[p]!=p or p==5 or (p==3 and not allow_three): continue
        t=p+1;h=(t&-t).bit_length()-1;t>>=h
        H=h;C=F(0);children=[];labels={p};ok=True
        while t>1:
            q=spf[t];t//=q
            if t%q==0 or q not in r or labels&r[q][0]:ok=False;break
            labels|=r[q][0];H+=r[q][1];C+=r[q][2];children.append(q)
        if ok:r[p]=(labels,H,C+(H+C)/p,tuple(children))
    assert set(r)=={p for p in records if p<=limit}
    for p,(_,H,Z,children) in r.items():
        v=records[p];assert H==v['H'] and Z==v['Z'] and children==v['children']
    return len(r)


# New certificate: a joint lattice gap for Z and curvature K, including 3.
from math import comb

ETA_Z=F(1,2**20)
ETA_K=F(1,8)
MARGIN=ETA_Z

def geometric_tail(coeffs,m):
    # sum_{j=m}^infinity polynomial(j)*2^-j, using exact geometric moments
    moments=[2,2,6,26,150]
    return sum(F(c*comb(i,k)*m**(i-k)*moments[k],2**m)
               for i,c in enumerate(coeffs) for k in range(i+1))

def evaluate_poly(a,z,order=0):
    ans=0
    for i,x in enumerate(a):
        if i<order:continue
        m=1
        for j in range(order):m*=i-j
        ans+=x*m*z**(i-order)
    return ans

def multiply(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r

def run():
    records,tests=generate(True)
    small=independent_small_check(records,True)
    polynomials={}
    coefficient_checks=0
    denominator_checks=0
    for p,r in records.items():
        L=r['H']+r['Z']
        K_child=sum((records[q]['K'] for q in r['children']),F(0))
        K=(1+F(1,p))*K_child+L*L/(p+1)
        r['K']=K
        assert K>0 and (p*p*K).denominator==1
        assert K.denominator in (1,p,p*p)
        if r['Z'].denominator!=1:assert K.denominator==p*p
        else:assert K.denominator in (1,p)
        denominator_checks+=1
        # Build the pure polynomial independently of derivative recurrence.
        # All degrees are <=32 in this bounded prefix, so exact coefficients are small.
        poly=[1];h=(p+1 & -(p+1)).bit_length()-1
        for q in r['children']:poly=multiply(poly,polynomials[q])
        poly=[0]*h+poly;poly[0]-=1;polynomials[p]=poly
        value=evaluate_poly(poly,2);d=evaluate_poly(poly,2,1);dd=evaluate_poly(poly,2,2)
        assert value==p and len(poly)-1==r['H']
        assert F(2*d,p)-r['H']==r['Z']
        assert F(2*d,p)**2-F(2*d+4*dd,p)==K
        coefficient_checks+=1
    labels=list(records); rr=list(records.values()); leaves=[p for p,v in records.items() if not v['children']]
    bits=[records[p]['mask'] for p in leaves];groups=[[] for b in bits]
    for i,v in enumerate(rr):groups[next(k for k,b in enumerate(bits) if v['mask']&b)].append(i)
    lo=[v['Z'].numerator*SCALE//v['Z'].denominator for v in rr]
    hi=[-(-v['Z'].numerator*SCALE//v['Z'].denominator) for v in rr]
    rem=[0]*(len(groups)+1)
    for k in range(len(groups)-1,-1,-1):rem[k]=rem[k+1]+max([0]+[hi[i] for i in groups[k]])
    ztail=F(M*M+11*M+26,2**M)
    ktail=F(M**3+19*M*M+492*M+1358,2**M)
    # Independent exact moments confirm the elementary analytic formulas.
    assert geometric_tail([F(7),F(9,2),F(1,2)],M)==ztail
    assert geometric_tail([423,F(451,2),8,F(1,2)],M)==ktail
    assert geometric_tail([98,77,16,1],1)==374
    assert 3+F(52,27)<5
    assert all(r['Z']<5 and r['K']<374 for r in rr)
    output=[]
    for t in range(1,5):
        lower=F(t)-ETA_Z-ztail;upper=F(t)+ETA_Z
        l=-(-(lower*SCALE).numerator//(lower*SCALE).denominator)
        u=(upper*SCALE).numerator//(upper*SCALE).denominator
        counts=[0,0,0,0,0]; hits=[]; nearest=[F(100),None]
        def visit(k,mask,low,high,chosen):
            counts[0]+=1
            if low>u:counts[1]+=1;return
            if high+rem[k]<l:counts[2]+=1;return
            if k==len(groups):
                counts[3]+=1
                z=sum((rr[i]['Z'] for i in chosen),F(0))
                if not lower<=z<=upper:return
                counts[4]+=1
                K=sum((rr[i]['K'] for i in chosen),F(0))
                # K_total belongs to [K,K+ktail]. The only nearest integers
                # can be floor(K), ceil(K+ktail), or integers in between.
                for j in range(int(K),int(K+ktail)+2):
                    gap=max(K-j,j-K-ktail,F(0))
                    if gap<nearest[0]:nearest[:]=[gap,{'prefix_Z':str(z),'prefix_K':str(K),'integer_K':j,'roots':[labels[i] for i in chosen]}]
                    if gap<=ETA_K:hits.append((str(z),str(K),j,[labels[i] for i in chosen]))
                return
            visit(k+1,mask,low,high,chosen)
            for i in groups[k]:
                if not mask&rr[i]['mask']:visit(k+1,mask|rr[i]['mask'],low+lo[i],high+hi[i],chosen+[i])
        visit(0,0,0,0,[])
        assert not hits,(t,hits[:3])
        output.append({'integer_Z':t,'nodes':counts[0],'pruned_above':counts[1],'pruned_below':counts[2],'terminal':counts[3],'Z_band_candidates':counts[4],'joint_hits':len(hits),'min_K_distance':str(nearest[0]) if nearest[1] else None,'min_witness':nearest[1]})
    # General mixed-forest curvature cap and positive increment tail.
    mixed_coeff=[676,780,277,30,1]
    assert 2*geometric_tail(mixed_coeff,1)==9656
    m=40
    mk_coeff=[39300,39404,9933,30,1]
    mk=F(2*m**4+68*m**3+20082*m*m+119184*m+217936,2**m)
    assert geometric_tail(mk_coeff,m)==mk
    mz=F(2*m**3+40*m*m+198*m+344,2**m)
    assert mz<ETA_Z/2 and mk<ETA_K/2
    assert F(133,27)+mz<5
    result={'status':'PASS','scope':'ALL_SIZE_PURE_JOINT_GAP_VIA_FINITE_CERTIFICATE_AND_ANALYTIC_TAIL','pure_prefix_cutoff':R,'pure_candidate_tests':tests,'pure_trees':len(records),'independent_spf_trees':small,'coefficient_checks':coefficient_checks,'curvature_denominator_checks':denominator_checks,'leaf_groups':[len(g) for g in groups],'Z_margin':str(ETA_Z),'K_margin':str(ETA_K),'pure_Z_tail':str(ztail),'pure_K_tail':str(ktail),'integer_Z_checks':output,'mixed_cutoff':2**m,'mixed_Z_tail':str(mz),'mixed_K_tail':str(mk),'new_H2_witnesses':0,'Lean_runs':0}
    print(json.dumps(result,indent=2))
    return result

if __name__=='__main__':
    result=run()
    Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2)+'\n')
