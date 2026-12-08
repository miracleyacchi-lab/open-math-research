#!/usr/bin/env python3
"""Exact bookkeeping controls of every case in the full paper theorem."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
cases = Counter()
checked = set()

def ordinary_blocks(count, capacity):
    extra = capacity-count
    assert 0 <= extra <= 4*count and extra % 2 == 0
    fives, threes = divmod(extra//2, 2)
    ones = count-fives-threes
    assert min(ones,threes,fives) >= 0
    return [(5,1,3,4,ones),(7,3,4,6,threes),(9,5,5,8,fives)]

def verify(a, gamma):
    if (a, gamma) in checked:
        return
    checked.add((a, gamma))
    assert a >= 257 and a % 2 == 1 and gamma > 0 and (gamma-a) % 4 == 0
    k = (3*a+gamma)//4
    epsilon = 4*(k % 2)
    assert (3*(a-epsilon)+gamma) % 8 == 0
    u = (3*(a-epsilon)+gamma)//8
    delta = (5*a-gamma-epsilon)//8
    rho = (a-3)//2
    assert 45*gamma <= 29*a-464 and 11*gamma <= 7*a-epsilon
    assert k == 2*u+3*epsilon//4 and 4*k == 3*a+gamma
    assert gamma < 2*rho+1 and gamma < 2*delta+1
    assert k < a and k-1 <= ((a-1)//2)**2
    if gamma <= rho-2:
        cases['inherited_low_surplus'] += 1
        return
    B = (a-gamma)//4
    d = (9*gamma-5*a+epsilon)//8
    assert d == gamma-delta and B >= 2 and d <= B
    if epsilon == 0 and d <= 0:
        blocks = ordinary_blocks(B,gamma)
        case = 'epsilon0_d_nonpositive_579'
    elif epsilon == 4 and d <= -2:
        assert 9*gamma <= 5*a-20 and delta-2 >= gamma
        blocks = ordinary_blocks(B-1,gamma) + [(4,0,2,3,1)]
        case = 'epsilon4_d_le_minus2_579_and_perfect4'
    elif epsilon == 4 and d in (-1,0):
        blocks = [(8,4,4,7,1)]
        if d == -1:
            blocks += [(7,3,4,6,1)]
        blocks += [(9,5,5,8,B-1-(d == -1))]
        case = 'epsilon4_coupled8_d_'+str(d)
    else:
        assert d >= 1
        blocks = [(9,5,5,8,B-d)]
        if epsilon == 0:
            blocks += [(11,7,6,10,d)]
            case = 'epsilon0_positive_9_11'
        else:
            blocks += [(10,6,5,9,1),(11,7,6,10,d-1)]
            case = 'epsilon4_positive_9_11_10'
        assert sum((output-reserve)*count for _,output,reserve,_,count in blocks) == d
    assert sum(x[0]*x[4] for x in blocks) == a
    assert sum(x[1]*x[4] for x in blocks) == gamma
    assert sum(x[2]*x[4] for x in blocks) == delta
    assert sum(x[3]*x[4] for x in blocks) == k
    assert all(count>=0 and 4*marks == 3*dim+output for dim,output,_,marks,count in blocks)
    # The large-projection source can avoid perfect padding even beyond delta.
    ell_max = gamma-rho+2
    assert ell_max <= (a-epsilon)-u
    cases[case] += 1

endpoint_checks = 0
for a in range(257, 2002, 2):
    K = min((41*a-116)//45, (10*a)//11)
    G = 4*K-3*a
    for gamma in range(a % 4, G+1, 4):
        verify(a,gamma)

for a in range(257,100002,2):
    K = min((41*a-116)//45,(10*a)//11)
    G = 4*K-3*a
    assert G >= 4*((9*a)//10)-3*a > 0
    for k in (K,K+1):
        gamma=4*k-3*a
        epsilon=4*(k%2)
        valid = 45*gamma<=29*a-464 and 11*gamma<=7*a-epsilon
        assert valid == (k==K)
    for gamma in (G,G-4,G-8):
        if gamma>0:
            verify(a,gamma)
    # Explicitly inspect all possible thin d values in either parity.
    for epsilon in (0,4):
        for d in (-2,-1,0,1):
            numerator=5*a-epsilon+8*d
            if numerator % 9 == 0:
                gamma=numerator//9
                if gamma>0 and (gamma-a)%4==0 and gamma<=G:
                    k=(3*a+gamma)//4
                    if 4*(k%2)==epsilon:
                        verify(a,gamma)
    endpoint_checks += 1

assert len(cases)==7
report={
    'status':'PASS',
    'scope':'Finite exact case/count/endpoint controls; the all-dimensional proof is in FULL_UNIVERSAL_DETECTOR.md.',
    'paper_sha256':sha256((HERE/'FULL_UNIVERSAL_DETECTOR.md').read_bytes()).hexdigest(),
    'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
    'parameter_cases':len(checked),
    'exact_endpoint_dimensions':endpoint_checks,
    'cases':dict(sorted(cases.items())),
}
(HERE/'FULL_ASSEMBLY_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
