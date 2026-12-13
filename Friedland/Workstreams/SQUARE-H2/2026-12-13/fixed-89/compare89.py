"""Compare Lean's packed candidate generator to independently verified inverses.
This runs Lean as a program. It is not kernel evaluation of Fixed89.all.
Run from the unpacked verification directory with Solver1009.olean on LEAN_PATH.
"""
from pathlib import Path
import subprocess,sys,time,os,struct,csv
import numpy as np
import gram
from verify107 import cases,P
if not __debug__:raise ValueError('Run without -O')
base=Path(__file__).resolve().parent
indices=[int(t['original_index']) for t in csv.DictReader((base/'pending.csv').open()) if int(t['original_index'])!=41]
assert len(indices)==89
chosen=list(map(int,sys.argv[1:])) or indices
assert set(chosen)<=set(indices)
def start():
    return subprocess.Popen(['lean','-j1','--run',str(base/'Run89.lean')],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def transmit(A):
    global nrows,ntests
    X=old(A)
    n=len(A)
    assert 0<n<=2048 and np.all((A>=0)&(A<P)&(A==np.floor(A))) and np.all((X>=0)&(X<P)&(X==np.floor(X)))
    q.stdin.write(struct.pack('<H',n)+A.astype('<u2').tobytes()+X.astype('<u2').tobytes())
    q.stdin.flush()
    line=q.stdout.readline()
    assert line==f'SAME {n}\n'.encode(),line
    nrows+=n
    ntests+=1
    return X
old=gram.checked
gram.checked=transmit
nrows=ntests=0
q=start()
try:
    cs=list(cases())
    for i in chosen:
        c=cs[i]
        a,m=c['a'],c['m']
        gram.specialize(c,{(9,217):1,(13,36):1,(11,441):2}.get((a,m),0))
        print(i,a,m,ntests,nrows,flush=True)
    q.stdin.write(b'\0\0')
    q.stdin.close()
    assert q.wait()==0 and not q.stdout.read()
    if chosen==indices:assert (ntests,nrows)==(353,132858)
    print('CANDIDATES_MATCH',len(chosen),ntests,nrows)
finally:
    if q.poll() is None:q.terminate()
