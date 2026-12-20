"""Reconstruct an actual first residual from fixed integer recipe output.
Then pack a continuous Krylov batch, with no use of unverified code."""
import sys,json
from collections import deque
from pathlib import Path
import numpy as np
from generate_small import recurrence, xgcd, poly
P=1009
BITS=32
B=1<<BITS
def split_and_peel(d,bank):
 o=1103*bank;c=1104*bank;n=1103
 rows=[{} for _ in range(n)];cols=[{} for _ in range(n)]
 for i,j,z in d['entries']:
    if o<=i<o+n and c<=j<c+n: rows[i-o][j-c]=cols[j-c][i-o]=z%P
 goneR=set();goneC=set();pivots=[]
 def take(i,j,z,side):
    assert z%P
    pivots.append([side,i,j,z]);goneR.add(i);goneC.add(j)
    for ii in list(cols[j]): del rows[ii][j]
    cols[j].clear()
    for jj in list(rows[i]): del cols[jj][i]
    rows[i].clear()
 while True:
    rr=[i for i in range(n) if i not in goneR and len(rows[i])==1]
    cc=[j for j in range(n) if j not in goneC and len(cols[j])==1]
    if not rr and not cc:break
    for i in rr:
        if len(rows[i])==1:
            j,z=next(iter(rows[i].items())); take(i,j,z,0)
    for j in cc:
        if len(cols[j])==1:
            i,z=next(iter(cols[j].items())); take(i,j,z,1)
 ri=[i for i in range(n) if i not in goneR];ci=[j for j in range(n) if j not in goneC]
 table={j:i for i,j in enumerate(ci)}
 edges=[sorted((table[j],v) for j,v in rows[i].items()) for i in ri]
 assert len(ri)==len(ci)
 assert all(edges)
 return edges,ri,ci,pivots
def pack(xs):return sum(int(x)<<(BITS*i) for i,x in enumerate(xs))
def prepare(d,bank,m,offset=0,full=False):
 rows,rmap,cmap,pivots=split_and_peel(d,bank)
 n=len(rows)
 i,j,z=np.array([(i,j,z) for i,r in enumerate(rows) for j,z in r],dtype='int64').T
 for tryseed in range(42,60):
    u0=np.random.default_rng(tryseed)
    D=u0.integers(1,P,n,dtype='int64');u=u0.integers(0,P,n,dtype='int64');v=u0.integers(0,P,n,dtype='int64')
    a=z*D[j]%P
    state=v.copy(); ts=[]; cs=[]; ms=[]; mc=[]; allmom=[]
    for k in range((2*n if full else offset+m)+1):
        if offset<=k<=offset+m: ts.append(state.copy())
        if k==2*n and full or not full and k==offset+m: break
        dc=int(u@state)
        allmom.append(dc%P)
        raw=np.zeros(n,dtype='int64')
        np.add.at(raw,i,a*state[j]);state=raw%P
        if offset<=k<offset+m:
            cs.append(raw//P);ms.append(dc%P);mc.append(dc//P)
    if full:
        L,Q=recurrence(np.array(allmom,dtype='int64'))
        if L!=n or len(Q)!=n+1:continue
        H=np.convolve(Q,allmom)[:2*n]%P
        if any(H[n:]):continue
        pp=poly(H[:n]); U,V=xgcd(Q,pp)
        aux={k:t.tolist() for k,t in dict(Q=Q,P=pp,U=U,V=V).items()}
    else:aux={}
    break
 else: raise AssertionError('retry candidates did not give full-degree')
 assert all(np.max(z)<(1<<22) for z in cs) and max(mc)<(1<<22)
 scales=D.tolist()
 sparse=[[(j,int(z)*scales[j]%P) for j,z in r] for r in rows]
 state_t=[pack(w) for w in np.asarray(ts).T]
 carries=[pack(w) for w in np.asarray(cs).T]
 # Integer equality, no truncation of a result beyond the actual time interval.
 slots=B**m
 assert all(sum(z*(state_t[j]%slots) for j,z in r)==state_t[i0]//B+P*carries[i0]
    for i0,r in enumerate(sparse))
 assert sum(int(uj)*(pj%slots) for uj,pj in zip(u,state_t))==pack(ms)+P*pack(mc)
 out=dict(block=d['block'],bank=bank,n=n,certificate_seed=tryseed,rows=sparse,row_to_bank=rmap,col_to_bank=cmap,pivots=pivots,D=scales,u=u.tolist(),v=v.tolist(),moments=allmom,
     state_t=[hex(x) for x in state_t],carry=[hex(x) for x in carries],
     checked_m=[] if offset else ms,observer=hex(pack(ms)),observer_carry=hex(pack(mc)),start=ts[0].tolist(),end=ts[-1].tolist(),batch=m,offset=offset,
     raw_entries=[(ii,j,z) for ii,r in enumerate(rows) for j,z in r],padded_bound=2208*1008*1023,target_bound=1023+1009*((1<<22)-1))
 return out|aux
if __name__=='__main__':
 d=json.loads(Path(sys.argv[1]).read_text())
 out=prepare(d,int(sys.argv[2]),int(sys.argv[3]),offset=int(sys.argv[5]) if len(sys.argv)>5 else 0,full=True)
 Path(sys.argv[4]).write_text(json.dumps(out,separators=(',',':'))+'\n')
 print('size',out['n'],'nnz',sum(map(len,out['rows'])),'pivots',len(out['pivots']),'verified temporal batch',out['batch'])
