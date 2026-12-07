#!/usr/bin/env python3
"""Test the concrete outstanding mixed-arm rank at critical odd point counts.

Uses the already independently reviewed actual-factor generator, but the
rank is the FULL original Jacobian. No compressed equations are used.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import subprocess
import time
import numpy as np

ROOT=Path(__file__).resolve().parent.parent
OUT=Path(__file__).resolve().parent/'full_checks'
OUT.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('prior_odd_generator',ROOT/'continuation_odd/verify_partial.py')
gen=importlib.util.module_from_spec(spec);spec.loader.exec_module(gen)

def one(t,h,q,p,trial=0):
    a=2*t+3;m=h+2*q;n=a*m*m
    r=(n+a+2*m-3)//(a+2*m-2);k=r-a*q
    assert k>=0 and h<=t
    a0,m0,pure,F=gen.factors(t,h,q,k,p,False,trial)
    assert (a0,m0,len(F))==(a,m,r)
    name=f'a{a}_m{m}_h{h}_k{k}_p{p}_trial{trial}'
    data=f'{a} {m} {r} {p}\n'+''.join(' '.join(map(str,np.concatenate(f)))+'\n' for f in F)
    (OUT/(name+'.txt')).write_text(data)
    start=time.monotonic()
    proc=subprocess.run([str(ROOT/'audit/literal_jacobian'),str(OUT/(name+'.txt'))],capture_output=True,text=True)
    assert proc.returncode in (0,2),proc.stderr
    (OUT/(name+'.log')).write_text(proc.stdout+proc.stderr)
    rank=int(re.search(r' rank=(\d+) ',proc.stdout).group(1))
    partial=a*max(0,h*h-(2*(t-h)+1)*q-k)
    row=dict(a=a,m=m,t=t,h=h,q=q,k=k,r=r,p=p,trial=trial,rank=rank,corank=n-rank,
             expected_partial_corank=partial,mixed_rank_observed=partial-(n-rank),
             mixed_target_dimension=2*k*(m-1),slack=r*(a+2*m-2)-n,
             factor_file=name+'.txt',sha256=hashlib.sha256(data.encode()).hexdigest(),
             stdout=proc.stdout,seconds=round(time.monotonic()-start,3))
    print(json.dumps(row),flush=True)
    return row

def main():
    cases=[(3,3,3),(3,3,4),(3,2,4),(4,4,4),(4,3,4),(4,4,5),
           (5,5,4),(5,5,5),(5,4,5),(6,5,5),(6,6,5)]
    rows=[]
    for p in (1009,1013):
        for t,h,q in cases:
            a=2*t+3;m=h+2*q;r=(a*m*m+a+2*m-3)//(a+2*m-2)
            if r<a*q:
                print('SKIP_NEGATIVE_K',t,h,q,flush=True);continue
            rows.append(one(t,h,q,p))
    (OUT/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
    print('FULL_ODD_CRITICAL_RESULTS',len(rows),'FULL',sum(x['corank']==0 for x in rows),flush=True)

if __name__=='__main__':main()
