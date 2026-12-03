#!/usr/bin/env python3
"""Check the literal finite exceptions using only the Python standard library."""
import json
from pathlib import Path
cases=json.loads(Path(__file__).with_name('F034_small_core_flow_certificates.json').read_text())
required={(n,m,u) for n in range(3,7) for m in range(n+1,min(2*n,8)) for u in (False,True)}
assert {(d['n'],d['M'],d['upper']) for d in cases}==required
assert len(cases)==len(required)==16
for d in cases:
    n,m,u=d['n'],d['M'],d['upper'];N=m*(m-1);R=((n-2)*N+(n-1 if u else 0))//n
    selected=set(map(tuple,d['selected']));missing=set(map(tuple,d['missing']))
    assert len(selected)==R and len(missing)==N-R and not selected&missing
    assert selected|missing=={(i,j) for i in range(m) for j in range(m) if i!=j}
    used=set();tests={e:set() for e in missing}
    for mode,i,j,k,l in d['targets']:
        assert (i,j) in selected and (k,l) in missing and (mode,i,j) not in used
        assert mode in ('v','h')
        label=i if mode=='v' else j
        assert (l==j if mode=='v' else k==i) and label not in (k,l) and label not in tests[k,l]
        used.add((mode,i,j));tests[k,l].add(label)
    if u:assert all(len(v)==n-2 for v in tests.values())
    else:assert len(used)==2*R and all(len(v)<=n-2 for v in tests.values())
print('ALL_16_LITERAL_SMALL_CORE_FLOW_CERTIFICATES_VERIFIED')
