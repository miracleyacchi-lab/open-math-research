"""Independent finite-certificate verifier. Does not import the generator."""
from fractions import Fraction
from math import isqrt, prod
from collections import Counter
from pathlib import Path
import json


def verify():
    d=json.loads(Path('result.json').read_text()); W=d['Wmax']; assert W==16
    rows=d['periods']; rev=[list(map(int,l.split())) for l in Path('gaps_verified.tsv').read_text().splitlines()]
    assert [r[:3] for r in rows]==[r[:3] for r in rev] and [r[0] for r in rows]==list(range(2,W+1))
    assert all(D==5**T and 0<g<=4*D//5 and pow(2,4*D//5,D)==1 and pow(2,2*D//5,D)!=1 and pow(2,4*D//25,D)!=1 for T,D,g,x,n,c in rows)
    # Independent current-progression verification was run by verify_gap.cpp.
    # Recompute the bound without relying on stored cap.
    K=1
    while 2**K<=2*5**W:K+=1
    bound=2*(K+20+sum(r[2]-1 for r in rows))-1
    assert d['K']==K and d['s_cap']==bound
    expected=[s for s in range(7,bound+1,2) if s%5]
    assert [z['s'] for z in d['candidates']]==expected
    counts=Counter();checked=0;survivors=[]
    for z in d['candidates']:
        s=z['s'];m=(s-1)//2
        # Determine the charged sign by direct division, independently of m mod4.
        raw=[2**s+sg*2**(m+1)+1 for sg in (-1,1)]; charge=[x for x in raw if x%5==0]
        assert len(charge)==1 and charge[0]%25!=0
        p=charge[0]//5; cost=1
        for i,v in enumerate(z['chain']):
            assert v==p and p>1
            checked+=1
            # Peel by exact valuation using repeated powers, not integer division loop.
            h=0;t=0
            while (p+1)%2**(h+1)==0:h+=1
            while (p+1)%5**(t+1)==0:t+=1
            if i+1<len(z['chain']):
                assert p%3==1 and p%2 and p not in (2,5)
                p=(p+1)//(2**h*5**t);cost+=t;assert cost<=W
        result=z['result'];kind=result['kind'];counts[kind]+=1
        if kind=='mod3':assert p==result['p'] and p%3!=1
        elif kind=='nonordinary':assert p==result['p'] and (p in (2,5) or p%2==0)
        elif kind=='composite':
            r=result['divisor'];assert p==result['p'] and 1<r<p and p%r==0
        elif kind=='over_budget':assert p==result['p'] and cost+t==result['W']>W
        elif kind=='local_prime_chain':
            assert result['chain']==z['chain'] and all(all(v%r for r in range(2,isqrt(v)+1)) for v in z['chain'])
            assert (p+1)//(2**h*5**t)==1 and cost+t==result['W']<=W
            survivors.append(s)
        else:raise AssertionError(kind)
    assert survivors==[11]
    assert counts=={k:v for k,v in d['totals'].items() if k!='chain_vertices'} and checked==d['totals']['chain_vertices']
    c=d['survivor_control'];data={int(p):v for p,v in c['binary_forest'].items()}
    roots=set(data)-{q for h,t,cs in data.values() for q in cs}
    assert roots=={397,2113} and 5*prod(roots)==2**22+1
    for p,(h,t,cs) in data.items():
        assert p+1==2**h*5**t*prod(cs) and all(q<p and q in data for q in cs)
        assert all(p%r for r in range(2,isqrt(p)+1))
    H=sum(h for h,t,cs in data.values());X=1+sum(t for h,t,cs in data.values());Y=22-H
    # Global D5 cannot contain 7,19 or their supplier 13; all ordinary primes
    # other than 3 are 1 mod 6. Hence seven slots start at 31,37,...,67.
    upper=Fraction(4,3)*prod(1+Fraction(1,p) for p in range(31,31+6*(Y-2),6))
    lower=Fraction(2**(Y+1)*125,5**X*126)
    assert upper==Fraction(c['upper_five']) and lower==Fraction(c['lower_five_e_ge_3']) and upper<lower
    return dict(status='CHARGED_HALF_INDEPENDENT_CERTIFICATES_ACCEPTED',period_rows=len(rows),
                period_residues_implicit=sum(4*r[1]//5 for r in rows),s_cap=bound,
                candidate_count=len(expected),checked_chain_vertices=checked,counts=counts,
                local_survivors=survivors,global_survivors=[],X=X,Y=Y,upper_five=str(upper),lower_five=str(lower))

if __name__=='__main__': print(json.dumps(verify(),sort_keys=True,indent=2))
