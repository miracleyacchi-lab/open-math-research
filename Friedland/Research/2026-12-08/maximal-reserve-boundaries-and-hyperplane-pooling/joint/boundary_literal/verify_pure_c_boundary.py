"""Complementary pure-C literal controls using a pinned original-equation engine.

Only the factor producer, monomial permutation, and rectangular residual-shape
assertion are adapted.  No radial or mixed equation and no core correction is
changed.  In particular no predicted reduced detector is supplied.
"""
from pathlib import Path
import hashlib
import importlib.util
import inspect
import json
import numpy as np

HERE=Path(__file__).resolve().parent
SOURCE=HERE/'PREVIOUS_LITERAL_EQUATIONS.py'
spec=importlib.util.spec_from_file_location('pinned_boundary_engine',SOURCE)
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
P=old.PRIME
raw=SOURCE.read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='924759da2370f5cb7aa7b0f077fff1b12762ffb9'

# Source-level adaptation is deliberately confined to the assertion of residual
# shape: the new theorem uses rho columns and gamma>=rho residual rows.
literal_source=inspect.getsource(old.literal_case)
needle='assert residual.shape == (gamma, gamma)'
assert literal_source.count(needle)==1
literal_source=literal_source.replace(needle,'assert residual.shape == (4*k-nu*a, gamma)')
exec(compile(literal_source,'pinned_literal_rectangular_assertion','exec'),old.__dict__)

CURRENT={}

def rank(a):
    return len(old.rref(a,a.shape[1],P)[1])

def kernel(a):
    rr,piv=old.rref(a,a.shape[1],P)
    free=[j for j in range(a.shape[1]) if j not in piv]
    K=np.zeros((a.shape[1],len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    K[piv,:]=-rr[:len(piv),free]%P
    assert not np.any(a@K%P)
    return K

def factors(nu,a,rho,prime=P):
    assert nu==1 and prime==P
    s=(a-1)//2;j=s%4;k=(3*s+j)//4
    assert rho==s-1
    nodes=list(range(1,a+1))
    two=CURRENT['two']
    U=np.ones((a,1),dtype=np.int64)
    if two:
        U=np.column_stack([U,[pow(t,s-2,P) for t in nodes]])
    KU=kernel(U.T)
    rng=np.random.default_rng(CURRENT['seed'])
    X=rng.integers(0,P,(k,KU.shape[1]),dtype=np.int64)@KU.T%P
    assert rank(X)==k
    KX=kernel(X)
    alpha=U.copy()
    for col in KX.T:
        proposal=np.column_stack([alpha,col])
        if rank(proposal)>alpha.shape[1]:
            alpha=proposal
        if alpha.shape[1]==rho:
            break
    assert alpha.shape==(a,rho) and rank(alpha)==rho
    assert not np.any(X@alpha%P)
    ym=np.zeros((k,s),dtype=np.int64);ym[:,s-1]=1
    CURRENT['factor_hash']=hashlib.sha256(json.dumps(
        {'nodes':nodes,'X':X.tolist(),'alpha':alpha.tolist()},separators=(',',':')).encode()).hexdigest()
    return nodes,X.T,ym,ym.copy(),alpha

def powers(s,rho,I):
    assert old.is_ideal(I) and len(I)==rho
    two=CURRENT['two']
    assert rho==s-1
    if not two:
        # Pure C-axis needs the formerly omitted power 3, paired with Y=s+2.
        yc=[s+2]+[v for v in range(s+1,2*s) if v!=s+2]
        zc=list(range(3,s+2))
        length=rho
    else:
        yc=list(range(s+1,2*s))
        zc=list(range(4,s+2))+[3]
        length=rho-1
    assert len(yc)==len(zc)==rho
    assert len(set(yc))==len(set(zc))==rho
    return yc,zc,[length],[0],[rho*i+c for i,_,c in I]

old.factors=factors
old.adaptive_powers=powers

def main():
    cases=[];failed=[]
    for a in (9,15,37,39):
        s=(a-1)//2;rho=s-1;j=s%4;k=(3*s+j)//4
        for two in (False,True):
            I=[(0,0,c) for c in range(rho-int(two))]
            if two:I.append((1,0,0))
            label='two_first_levels_C_projection' if two else 'pure_C_axis_special_power3'
            for attempt in range(20):
                CURRENT.clear();CURRENT.update(two=two,seed=202612080000+a*100+int(two)*20+attempt)
                try:
                    result=old.literal_case(1,a,rho,I,label)
                    break
                except AssertionError as exc:
                    failed.append({'a':a,'two':two,'attempt':attempt,'seed':CURRENT['seed'],'reason':str(exc)})
            else:
                raise AssertionError('20 failed literal specializations')
            result.pop('special_scale',None)
            result.update(rho=rho,head_surplus=4*k-a,residual_shape=[4*k-a,rho],
                          seed=CURRENT['seed'],attempt=attempt,
                          factor_sha256=CURRENT['factor_hash'],
                          checked_core_corrections_zero_because_star_support=True)
            assert result['actual_homogeneous_rank']==a*a
            assert result['actual_augmented_rank']==a*a+rho
            cases.append(result)
            print(json.dumps({'a':a,'rho':rho,'gamma':4*k-a,'label':label,
                              'homogeneous_rank':a*a,'augmented_rank':a*a+rho}),flush=True)
    output={'status':'PASS','prime':P,'systems':len(cases),'cases':cases,
            'failed_specializations':failed,
            'pinned_engine_blob':'924759da2370f5cb7aa7b0f077fff1b12762ffb9',
            'equations_unchanged':True,
            'adapted_assertion':'residual.shape == (4*k-nu*a, gamma)',
            'lifting':'Nullspace pivot formulas are rational over integer nodes and their denominators are units modulo P. The chosen integer coefficients therefore lift to the same rational fixed-support parameter family.',
            'scope':'Complementary finite controls only; not the proof for all odd dimensions.'}
    (HERE/'PURE_C_BOUNDARY_LITERAL_CHECKS.json').write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps({'status':'PASS','systems':len(cases),'retries':len(failed)}),flush=True)

if __name__=='__main__':main()
