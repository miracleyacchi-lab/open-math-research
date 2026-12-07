"""Exact odd square seed reduction; arithmetic only, no rank certificates."""
from pathlib import Path
from math import isqrt
import json

def ceildiv(x, y):
    assert y > 0
    return -(-x // y)

def rank(a, m):
    return ceildiv(a*m*m, 2*m+a-2)

def thresholds(a):
    assert a >= 7 and a % 2 == 1
    b=a-2; C=a*b*b
    return {'even':2*ceildiv(C-3*b,12), 'odd':(C-b)//2}

def correction(a, m):
    b=a-2; C=a*b*b; n=2*m+b; eta=3 if m%2 else 1
    return ceildiv(C+eta*n,4*n)

def jump_seeds(a):
    b=a-2; C=a*b*b
    seeds=[]
    parity_lists={}
    for eps in (0,1):
        m=a if eps else a+1
        eta=3 if eps else 1
        par=[]
        while True:
            n=2*m+b
            k=ceildiv(C+eta*n,4*n)
            par.append(m)
            # Direct interval checks are deliberately retained.
            assert n>=ceildiv(C,4*k-eta)
            if k==1:
                break
            right=(C-1)//(4*(k-1)-eta)
            assert n<=right
            right-= (right-n)%4
            next_n=right+4
            assert next_n>n and (next_n-b)%2==0
            m=(next_n-b)//2
        parity_lists['odd' if eps else 'even']=par
        seeds.extend(par)
    seeds.sort()
    assert parity_lists['even'][-1]==thresholds(a)['even']
    assert parity_lists['odd'][-1]==thresholds(a)['odd']
    L=isqrt(C)
    if L*L<C: L+=1
    assert len(seeds)<=L+2
    return seeds, parity_lists

def width_one_eligible(a, target):
    if target<=a: return False
    s=(a-1)//2; u=s//2; m=target-1
    r=rank(a,m)
    return r>=s*(m-u) and rank(a,target)==r+s+1

def direct_seeds_and_checks(a):
    b=a-2; C=a*b*b
    t=thresholds(a)
    result=[]; checked=0
    for m in range(a,t['odd']+3):
        n=2*m+b; eta=3 if m%2 else 1
        r=rank(a,m)
        assert r==(2*a*m-a*b)//4+correction(a,m)
        assert correction(a,m)==1 if m>=t['odd' if m%2 else 'even'] else correction(a,m)>=2
        if m<a+2 or r<rank(a,m-2)+a:
            result.append(m)
        else:
            assert r==rank(a,m-2)+a
        if m>=a+2:
            assert correction(a,m)<=correction(a,m-2)
        # Verify exact one-step slack expression and equivalence of its ceiling gate.
        s=(a-1)//2
        sigma=r*n-a*m*m
        next_slack=sigma+2*(r-s*m)+s*a
        assert next_slack==(r+s+1)*(n+2)-a*(m+1)*(m+1)
        assert (rank(a,m+1)==r+s+1)==(0<=next_slack<n+2)
        checked+=1
    return result,checked

def main():
    rows=[]; all_checked=0
    for a in range(7,102,2):
        seeds, pars=jump_seeds(a)
        direct,count=direct_seeds_and_checks(a)
        assert direct==seeds
        removed=[m for m in seeds if width_one_eligible(a,m)]
        retained=[m for m in seeds if m not in set(removed)]
        rows.append({'a':a,'thresholds':thresholds(a),'seed_count':len(seeds),
                     'seeds':seeds,'width_one_removed':removed,
                     'retained_seed_count':len(retained),'retained_seeds':retained})
        all_checked+=count
    # Larger axes: endpoint and plateau arithmetic only; no claims of width scans.
    large=[]
    for a in (103,151,201,301,501,1001):
        seeds,pars=jump_seeds(a)
        C=a*(a-2)**2;L=isqrt(C)+(isqrt(C)**2<C)
        large.append({'a':a,'thresholds':thresholds(a),'seeds':len(seeds),'upper_bound':L+2})
    data={'status':'pass','scope':'Exact ceiling identities, finite anchor enumeration, and width-one numerical hypotheses only. No tangent-rank computation.',
          'direct_checked_formats':all_checked,'direct_odd_axes':'7,9,...,101','rows':rows,'large_axis_endpoint_checks':large}
    Path(__file__).with_name('results.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k!='rows'},indent=2))
    for row in rows[:5]: print(json.dumps(row))

if __name__=='__main__':main()
