"""Reconstruct original partial tangent matrices; no Schur formulas in rank computation."""
from pathlib import Path
import hashlib
import json
import random
import subprocess

HERE = Path(__file__).resolve().parent
BINARY = Path('/tmp/friedland_odd_partial_audit')
CASES = [
    (1,1,1,0),(1,1,2,0),(2,1,1,0),
    (2,2,1,0),(2,2,1,1),(2,2,2,0),(2,2,2,1),
    (2,2,3,1),(2,2,4,0),(3,2,1,0),(3,2,1,1),
    (3,2,2,0),(3,3,1,0),(3,3,2,2),(3,3,3,2),
]

def make_factors(t,h,q,k,p,mode,seed):
    rng=random.Random(seed)
    a=2*t+3; m=h+2*q; pure=a*q
    residual=max(0,h*h-(2*(t-h)+1)*q-k)
    expected=a*(m*m-residual)
    if mode=='zero_tail_control':
        assert (t,h,q,k)==(2,2,4,0)
        expected-=3*q
    rows=[f'{a} {m} {pure} {k} {p} {expected}']
    def rand(n):return [rng.randrange(p) for _ in range(n)]
    for block in range(q):
        for j in range(3):
            x=rand(3)+[0]*(2*t)
            y=[0]*m; z=[0]*m
            if mode in ('canonical_curve','zero_tail_control'):
                heads=((1,0),(0,1),(1,1))[j]
                y[2*block:2*block+2]=heads
                z[2*block:2*block+2]=heads
                if j==2 and mode=='canonical_curve':
                    y[2*q:]=rand(h); z[2*q:]=rand(h)
            else:
                y[2*block:2*block+2]=rand(2)
                z[2*block:2*block+2]=rand(2)
                y[2*q:]=rand(h); z[2*q:]=rand(h)
            rows.append(' '.join(map(str,x+y+z)))
        for pair in range(t):
            for point in range(2):
                x=[0]*a; x[3+2*pair:5+2*pair]=rand(2)
                y=[0]*m; z=[0]*m
                y[2*block:2*block+2]=rand(2)
                z[2*block:2*block+2]=rand(2)
                y[2*q:]=rand(h); z[2*q:]=rand(h)
                rows.append(' '.join(map(str,x+y+z)))
    for mark in range(k):
        y=[0]*(2*q)+rand(h); z=[0]*(2*q)+rand(h)
        rows.append(' '.join(map(str,y+z)))
    return '\n'.join(rows)+'\n'

def main():
    subprocess.run(['g++','-O3','-std=c++17',str(HERE/'literal_partial.cpp'),'-o',str(BINARY)],check=True)
    results=[]
    all_cases=[(case,'generic') for case in CASES]
    all_cases += [((2,2,4,0),'canonical_curve'),((2,2,4,0),'zero_tail_control')]
    for p in (1009,1013):
        for number,(case,mode) in enumerate(all_cases):
            t,h,q,k=case
            seed=1000003*p+97*number
            contents=make_factors(t,h,q,k,p,mode,seed)
            filename=f'factors_t{t}_h{h}_q{q}_k{k}_{mode}_{p}.txt'
            path=HERE/filename
            path.write_text(contents)
            run=subprocess.run([str(BINARY),str(path)],capture_output=True,text=True)
            if not run.stdout.strip():
                raise RuntimeError((run.returncode,run.stderr))
            row=json.loads(run.stdout)
            row.update(t=t,h=h,q=q,k=k,mode=mode,seed=seed,
                       factor_file=filename,sha256=hashlib.sha256(contents.encode()).hexdigest(),
                       returncode=run.returncode)
            results.append(row)
            print(json.dumps(row),flush=True)
    (HERE/'odd_partial_results.json').write_text(json.dumps(results,indent=2)+'\n')
    failures=[r for r in results if r['rank']!=r['expected'] or r['returncode']]
    print('ODD_PARTIAL_LITERAL_CHECKS',len(results),'FAILURES',len(failures),flush=True)
    assert not failures,failures

if __name__=='__main__':main()
