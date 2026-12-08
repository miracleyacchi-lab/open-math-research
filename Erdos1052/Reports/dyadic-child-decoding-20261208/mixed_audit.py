"""Relaxed mixed-leaf subset certificate; all candidates with h+w odd retained
unless elementary divisibility by a small prime proves composite.
No primality assumption for retained mixed candidates. Exact lower bounds.
"""
import json
from audit import lucas_lehmer,log5,log5_independent,prime,decode

def normalize(n):return n if n%4==1 else -n

def verify(B,C):
    M=1<<B;N=M//4;mask=N-1
    hs=[h for h in range(2,B) if lucas_lehmer(h)]
    # Mandatory child 3. Other pure factors use the exact Lucas-Lehmer list.
    pure=[]
    logs=[log5((1-(1<<h))%M,B) for h in hs]
    for i in range(1,1<<len(hs),2):
        S=[h for j,h in enumerate(hs) if i>>j&1]
        d=sum(logs[j] for j in range(len(hs)) if i>>j&1)%N
        pure.append((d,S))
    # small primes are used only for witnessed compositeness. Keep a
    # prime equal to the divisor. No assumption on other candidates.
    trial=[p for p in range(3,1000,2) if prime(p)]
    mixed=[]
    for w in range(1,C+1):
        for h in range(1,B):
            if (h+w)%2==0:continue
            q=(1<<h)*5**w-1
            if q in (2,3,5) or q<3:continue
            if any(q!=p and q%p==0 for p in trial):continue
            x=normalize(q)%M;d=log5(x,B)
            assert d==log5_independent(x,B)
            mixed.append((w,h,d))
    best=[None]*(C+1);counts=[0]*(C+1);checks=0
    # All admissible subsets of mixed labels with total charge <=C.
    # Distinct pairs give distinct q by unique factorization. Some
    # mixed candidates may be composite, so this is a relaxation.
    def visit(start,c,d,selected):
        nonlocal checks
        counts[c]+=1
        for v,S in pure:
            w=(-d-v)&mask
            value=w+c
            if best[c] is None or value<best[c][0]:
                best[c]=(value,w,S,list(selected))
            checks+=1
        for j in range(start,len(mixed)):
            w,h,v=mixed[j]
            if c+w>C:continue
            visit(j+1,c+w,(d+v)&mask,selected+[(h,w)])
    visit(0,0,0,[])
    results=[]
    for c in range(C+1):
        choices=[b for b in best[:c+1] if b is not None]
        value,w,S,sel=min(choices,key=lambda t:t[0])
        x=1
        for h in S:x=x*(1-(1<<h))%M
        for h,z in sel:x=x*normalize((1<<h)*5**z-1)%M
        assert pow(5,w,M)*x%M==1
        assert value==w+sum(z for h,z in sel)
        results.append({'budget':c,'min_local_charge':value,'root_charge':w,'pure_h':S,'mixed_hw':sel})
    return {'B':B,'k_min':B-1,'mixed_candidates':len(mixed),'pure_choices':len(pure),'mixed_subsets_by_charge':counts,'congruence_checks':checks,'results':results}

if __name__=='__main__':
    print(json.dumps([verify(B,3) for B in (40,64,96)],sort_keys=True,indent=2))
