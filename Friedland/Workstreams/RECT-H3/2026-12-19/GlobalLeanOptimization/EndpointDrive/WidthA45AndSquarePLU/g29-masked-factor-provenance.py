"""Deterministic finite-field source for masked PLU tiles, not a Lean proof."""
import argparse,hashlib,importlib.util,json
from pathlib import Path
import numpy as np
a=argparse.ArgumentParser()
a.add_argument('evidence',type=Path)
a.add_argument('candidates',type=Path)
a.add_argument('output',type=Path)
o=a.parse_args();o.output.mkdir(parents=True,exist_ok=True)
spec=importlib.util.spec_from_file_location('g29',o.evidence/'g29_25_47_75.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
N=1103;p=1009
data=json.loads(o.candidates.read_text())['sides']
fixed=json.loads((o.evidence/'g29_25_47_75_light.json').read_text())['blocks']['0,1']['cols']
rr=g.rows((0,1));all_A,_=g.mat(rr,(0,1),*g.values(1))
def sha(v):return hashlib.sha256(np.asarray(v,dtype='<u2').tobytes()).hexdigest()
result=[]
for k in (0,1):
    side=data[str(k)]
    ids=[j for j,row in enumerate(rr) if j in fixed and row[2]==(k,)]
    assert ids==side['physical_ids']
    A=all_A[ids,k*(N+1):k*(N+1)+N]
    U=A.copy()
    L=np.eye(N,dtype=np.int64)
    e=np.arange(N); swaps=[]
    for t in range(N):
        first=np.flatnonzero(U[t:,t]);assert first.size
        m=t+int(first[0])
        if m!=t:
            swaps.append([t,m]);e[[t,m]]=e[[m,t]]
            U[[t,m]]=U[[m,t]];L[[t,m],:t]=L[[m,t],:t]
        f=U[t+1:,t]*pow(int(U[t,t]),-1,p)%p; L[t+1:,t]=f
        U[t+1:,t:]=(U[t+1:,t:]-f[:,None]*U[t:t+1,t:])%p
    assert swaps==side['row_swaps']
    assert np.array_equal(A[e],(L@U)%p)
    assert (np.diag(L)==1).all() and (np.diag(U)>0).all()
    assert not np.any(np.triu(L,1)) and not np.any(np.tril(U,-1))
    lo=L[np.tril_indices(N,-1)]
    up=U[np.triu_indices(N,1)]
    di=np.diag(U).copy()
    np.savez_compressed(o.output/f'bank{k}.npz',lower=lo.astype('<u2'),upper=up.astype('<u2'),
        diagonal=di.astype('<u2'),perm=e.astype('<u2'))
    result.append(dict(bank=k,n=N,swaps=swaps,lower_count=len(lo),upper_count=len(up),
        lower_sha256_u16le=sha(lo),upper_sha256_u16le=sha(up),diag_sha256_u16le=sha(di),
        perm_sha256_u16le=sha(e),permuted_literal_sha256_u16le=sha(A[e])))
out=json.dumps(result,indent=2)+'\n'
(o.output/'manifest.json').write_text(out)
print(out)
