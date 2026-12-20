"""Emit chronological tapes for a verified split residual. No repeated Krylov prefixes.
Small numeric wraps are kept separate from original-recipe equality proofs."""
import argparse,json
from pathlib import Path
from itertools import islice
import numpy as np

P=1009
BITS=32
B=1<<BITS
def pack(a): return int.from_bytes(np.asarray(a,dtype='<u4').tobytes(),'little')
def replay(d, batch, skip):
 n=d['n']; L=2*n
 rows=d['rows']
 y,z,k=np.array([(i,j,c) for i,r in enumerate(rows) for j,c in r],dtype='int64').T
 u=np.array(d['u'],dtype='int64'); w=np.array(d['v'],dtype='int64')
 assert len(w)==len(u)==n and all(0<=t<P for t in d['u']+d['v'])
 assert len(d['moments'])==L
 assert all(len(set(j for j,c in row))==len(row) and all(0<=j<n and 0<c<P for j,c in row) for row in rows)
 t=0
 while t<L:
    m=min(skip if t==0 and skip else batch,L-t)
    states=[w.copy()]; carry=[]; C=[]; obs=[]
    for at in range(t,t+m):
        s=int(u@w)
        assert s%P==d['moments'][at]
        obs.append(s%P);C.append(s//P)
        z2=np.zeros(n,dtype='int64');np.add.at(z2,y,k*w[z])
        w=z2%P; states.append(w.copy());carry.append(z2//P)
    if t or not skip:
        W=[pack(a) for a in np.asarray(states).T]
        Q=[pack(a) for a in np.asarray(carry).T]
        U=pack(C); S=pack(obs); lim=B**m
        assert np.max(states)<1024 and np.max(carry)<1<<22 and max(C)<1<<22
        assert all(sum(c*(W[j]%lim) for j,c in r)==W[i]//B+P*Q[i] for i,r in enumerate(rows))
        assert sum(int(u[j])*(W[j]%lim) for j in range(n))==S+P*U
        yield t,dict(block=d['block'],bank=d['bank'],n=n,rows=rows,u=d['u'],
          state_t=list(map(hex,W)),carry=list(map(hex,Q)),observer=hex(S),observer_carry=hex(U),
          start=states[0].tolist(),end=states[-1].tolist(),batch=m,offset=t)
    t+=m
if __name__=='__main__':
 a=argparse.ArgumentParser()
 a.add_argument('split',type=Path);a.add_argument('directory',type=Path)
 a.add_argument('--width',type=int,choices=[8,16,32,64],default=32)
 a.add_argument('--skip-prefix',type=int,choices=[0,8,40],default=0)
 a.add_argument('--limit',type=int)
 opt=a.parse_args();opt.directory.mkdir(exist_ok=True,parents=True)
 d=json.loads(opt.split.read_text());lab=''.join(map(str,(*d['block'],d['bank'])))
 it=replay(d,opt.width,opt.skip_prefix)
 for t,row in (it if opt.limit is None else islice(it,opt.limit)):
    p=opt.directory/f'g29_{lab}_t{t:04d}.json'
    p.write_text(json.dumps(row,separators=(',',':'))+'\n')
    print(p.name,row['batch'],flush=True)
