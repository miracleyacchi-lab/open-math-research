#!/usr/bin/env python3
"""Exact original-matrix staged checks; identical factors in every stage.

The extended h range is the only change to the earlier generator's
parameter validation. The actual point construction is written out here
so the saved certificates do not rely on dynamically edited source.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import subprocess
import time
import numpy as np

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
OUT=HERE/'staged_checks'
OUT.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('prior_generator',ROOT/'continuation_odd/verify_partial.py')
gen=importlib.util.module_from_spec(spec);spec.loader.exec_module(gen)

def extended_factors(t,h,q,k,p,trial=0):
    assert h>=t+1 and 0<=k<=h*h and q>=1
    a=2*t+3;W=2*q;m=W+h
    seed=120710000+p+10000*t+1000*h+10*q+k+trial*10000000
    rng=np.random.default_rng(seed)
    F=[];slopes=[set() for _ in range(t)]
    heads=np.array([[1,0,1],[0,1,1]],dtype=np.int64)
    for b in range(q):
        for i in range(t):
            P=gen.invertible(2,p,rng);Z=gen.invertible(2,p,rng)
            for c in range(2):
                tau=int(rng.integers(0,p))
                while tau in slopes[i]:tau=int(rng.integers(0,p))
                slopes[i].add(tau)
                x=np.zeros(a,np.int64);x[2*i:2*i+2]=[1,tau]
                y=np.zeros(m,np.int64);z=y.copy()
                y[2*b:2*b+2]=P[:,c];z[2*b:2*b+2]=Z[:,c]
                y[W:]=rng.integers(0,p,h);z[W:]=rng.integers(0,p,h)
                F.append((x,y,z))
        X=gen.invertible(3,p,rng)
        u=rng.integers(0,p,h);v=rng.integers(0,p,h)
        for c in range(3):
            x=np.zeros(a,np.int64);x[2*t:]=X[:,c]
            y=np.zeros(m,np.int64);z=y.copy()
            y[2*b:2*b+2]=heads[:,c];z[2*b:2*b+2]=heads[:,c]
            if c==2:y[W:]=u;z[W:]=v
            F.append((x,y,z))
    for _ in range(k):
        x=rng.integers(0,p,a);y=np.zeros(m,np.int64);z=y.copy()
        y[W:]=rng.integers(0,p,h);z[W:]=rng.integers(0,p,h)
        F.append((x,y,z))
    return seed,F

def run(path,homogeneous=False):
    args=[str(HERE/'literal_staged'),str(path)]
    if homogeneous:args.append('homogeneous')
    start=time.monotonic()
    proc=subprocess.run(args,capture_output=True,text=True)
    assert proc.returncode in (0,2),(proc.returncode,proc.stderr)
    rows=[json.loads(s) for s in proc.stdout.splitlines()]
    suffix='_homogeneous.log' if homogeneous else '.log'
    path.with_name(path.stem+suffix).write_text(proc.stdout+proc.stderr)
    return rows,round(time.monotonic()-start,3)

def main():
    out=[]
    # Every old full certificate gets an actual partial-stage rank from
    # the SAME factors, with an independently oriented pivot implementation.
    old=json.loads((HERE/'full_checks/results.json').read_text())
    for v in old:
        src=HERE/'full_checks'/v['factor_file']
        raw=src.read_text();_,body=raw.split('\n',1)
        pth=OUT/(src.stem+'_staged.txt')
        data=f"{v['a']} {v['m']} {v['r']} {v['p']} {v['a']*v['q']} {v['h']}\n"+body
        pth.write_text(data)
        stages,sec=run(pth)
        assert stages[0]['corank']==v['expected_partial_corank'],(v,stages)
        assert stages[-1]['corank']==v['corank'],(v,stages)
        result=dict(kind='prior_same_factors',a=v['a'],m=v['m'],h=v['h'],q=v['q'],
                    k=v['k'],p=v['p'],factor_file=pth.name,
                    sha256=hashlib.sha256(data.encode()).hexdigest(),stages=stages,seconds=sec)
        out.append(result);print(json.dumps(result),flush=True)
    # Two core parities, both independent and overmarked first factors,
    # and a perfect case are included. These verify the NEW concrete
    # strip/kernel claims, not an extrapolated generic rank conjecture.
    for a,m in [(7,7),(7,8),(9,9),(9,10),(9,14),(11,11),(11,12),(13,13)]:
        t=(a-3)//2;h=t+1 if (m-t-1)%2==0 else t+2
        q=(m-h)//2;D=a+2*m-2;r=(a*m*m+D-1)//D;k=r-a*q
        nu=2*h-2*t-1;expected=a*(h*h-k+nu*q)
        for p in (1009,1013):
            seed,F=extended_factors(t,h,q,k,p)
            pth=OUT/f'extended_a{a}_m{m}_h{h}_k{k}_p{p}.txt'
            data=f'{a} {m} {r} {p} {a*q} {h}\n'+''.join(' '.join(map(str,np.concatenate(f)))+'\n' for f in F)
            pth.write_text(data)
            stages,sec=run(pth);hom,sec2=run(pth,True)
            assert stages[0]['corank']==expected,(a,m,p,stages,expected)
            assert hom[1]['corank']==a*nu*q,(a,m,p,hom)
            for j,st in enumerate(hom[2:]):
                assert st['corank']==a*nu*(q-j-1),(a,m,p,hom)
            if k<=a:
                expected_core_gain=k*min(h*h-k,2*h-2)
                assert stages[0]['corank']-stages[1]['corank']==expected_core_gain,(a,m,p,stages)
            result=dict(kind='extended_core',a=a,m=m,t=t,h=h,q=q,k=k,r=r,nu=nu,p=p,seed=seed,
                        expected_partial_corank=expected,slack=r*D-a*m*m,
                        factor_file=pth.name,sha256=hashlib.sha256(data.encode()).hexdigest(),
                        stages=stages,homogeneous_stages=hom,seconds=sec+sec2)
            out.append(result);print(json.dumps(result),flush=True)
    (OUT/'results.json').write_text(json.dumps(out,indent=2)+'\n')
    print('ALL_STAGED_CHECKS_PASS',len(out),flush=True)
if __name__=='__main__':main()
