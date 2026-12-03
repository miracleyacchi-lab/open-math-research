"""Independent exact certificate checker; no SciPy or floating-point decisions."""
import json
from fractions import Fraction as F
from math import prod
from global_jump import build
from modular_tail_bound import log_interval
from adaptive_prefix import audit

def check():
    j=json.load(open('global_jump_result.json')); d=build()
    P,rows,rhs,upper,base,B,w=(d[k] for k in ('P','rows','rhs','upper','base','B','w'))
    assert F(j['base'])==base and F(j['tail'])==d['T']
    labels=d['labels']; y=[F(j['dual_multipliers'].get(k,'0')) for k in labels]
    assert set(j['dual_multipliers'])<=set(labels) and min(y)>=0
    dual=sum(v*r for v,r in zip(y,rhs))+sum(max(F(0),ci-sum(v*row[i] for v,row in zip(y,rows))) for i,ci in enumerate(upper))
    target=F(log_interval(2/base)[0],d['H'])
    assert dual==F(j['dual']) and target==F(j['target']) and dual>=target
    assert set(j['chosen'])<=set(P);x=[int(p in j['chosen']) for p in P]
    assert all(sum(a*v for a,v in zip(row,x))<=r for row,r in zip(rows,rhs))
    Bp=B*prod(F(p+1,p) for p,z in zip(P,x) if z); ub=base*prod(v for v,z in zip(w,x) if z)
    assert Bp==F(j['finite_ratio_exact']) and ub==F(j['majorant_exact']) and Bp<2<=ub
    rows=rows+[[-v for v in upper]];rhs=rhs+[-target];labels=labels+['abundance_required']
    assert all(sum(a*v for a,v in zip(row,x))<=r for row,r in zip(rows,rhs))
    costs={'two':[d['factor'](p+1).get(2,0) for p in P],'count':[1]*len(P)}
    for kind,cost in costs.items():
        cert=j['lower_certs'][kind]; yy=[F(cert['multipliers'].get(k,'0')) for k in labels]
        assert set(cert['multipliers'])<=set(labels) and min(yy)>=0
        lb=-sum(v*r for v,r in zip(yy,rhs))+sum(min(F(0),ci+sum(v*row[i] for v,row in zip(yy,rows))) for i,ci in enumerate(cost))
        assert lb==F(cert['bound']) and lb>(53 if kind=='two' else 15)
    a=audit(j['chosen']); ref=json.load(open('adaptive_prefix_result.json'))
    assert a['upper']==ref['upper'] and a['cutoff']==227903678 and {str(k):v for k,v in a['maxima'].items()}==ref['maxima']
    assert F(a['upper'])>=2 and F(a['upper'])<ub
    print('EXACT_GLOBAL_DUAL_AND_ADAPTIVE_PREFIX_VERIFIED')
if __name__=='__main__':check()
