#!/usr/bin/env python3
"""Regenerate the reduced 231 actual adapted-factor systems.
Output pivot row indices and column masks, not dense matrices.
The producer is untrusted; Lean still has to replay the operations.
"""
import json, sys, numpy as np
from pathlib import Path
from time import perf_counter

HERE=Path(__file__).resolve().parent
SOURCE=HERE.parent/'adapted-factor-border'
sys.path.insert(0,str(SOURCE))
import verify as base
P=1009
traces=[]
def elim(A,n,full=False):
    A=np.asarray(A,dtype=np.int64).copy();r=0;ps=[];piv=[]
    for j in range(n):
        if r==len(A):break
        ks=np.flatnonzero(A[r:,j])
        if not len(ks):continue
        k=r+int(ks[0]);piv.append(k);ps.append(j)
        A[[r,k]]=A[[k,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,P)%P
        ids=np.arange(len(A)) if full else np.arange(r+1,len(A))
        ids=ids[(ids!=r)&(A[ids,j]!=0)]
        A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[r,j:])%P
        r+=1
    code=0
    for k in reversed(piv):code=code*max(1,len(A))+k
    mask=sum(1<<j for j in ps)
    traces.append([int(len(A)),int(n),int(r),int(full),hex(mask),str(code)])
    return r,A,ps
base.elim=elim
def main():
    st=perf_counter();out=[];counts={}
    inputs=json.loads((SOURCE/'audit.json').read_text())['profiles']
    for original in inputs:
        c=dict(original)
        kind=c['kind']
        if kind=='packet':c['templates']=c['window_templates']
        a,m,h,q,k,d,N,seed,p=[c[t] for t in ('a','m','h','q','k','d','N','seed','templates')]
        traces.clear()
        off,pool,active,_=base.build(c)
        assert len(traces)==a+p*(a+3)
        core=traces[:a];templates=[]
        for t in range(p):
            ts=traces[a+t*(a+3):a+(t+1)*(a+3)]
            templates.append(dict(x=ts[0],radial=ts[1:1+a],mixed=ts[-2]))
        traces.clear()
        if kind!='torus':
            nc=base.window_check(off,pool,d)
            assert len(traces)==2*nc
            stack=[dict(depart=traces[2*j],pending=traces[2*j+1]) for j in range(nc)]
            counts['windows']=counts.get('windows',0)+nc
        else:
            w=c['weights'] or [h*h*i for i in range(a)]+[h*j for j in range(h)]+list(range(h))
            weights=[w[i]+w[a+j]+w[a+h+l] for i,j,l in active]
            assert len(set(weights))==N
            order=sorted(range(N),key=weights.__getitem__)
            for t in range(0,N,d):
                cols=order[t:t+d]
                assert elim(pool[0][:,cols],len(cols))[0]==len(cols)
            stack=traces.copy();nc=len(stack)
            counts['torus_groups']=counts.get('torus_groups',0)+nc
        out.append(dict(kind=kind,a=a,m=m,h=h,q=q,k=k,d=d,N=N,seed=seed,
                        template_count=p,core=core,templates=templates,stack=stack))
        print('PASS',kind,a,m,'templates',p,'stack',nc,flush=True)
    alltr=[]
    for c in out:
        alltr+=c['core']
        for t in c['templates']:alltr += [t['x']]+t['radial']+[t['mixed']]
        if c['kind']=='torus':alltr+=c['stack']
        else:
            for s in c['stack']:alltr += [s['depart'],s['pending']]
    stats=dict(profiles=len(out),templates=sum(c['template_count'] for c in out),
       core_checks=sum(len(c['core']) for c in out),
       mixed_checks=sum(c['template_count'] for c in out),
       radial_checks=sum(c['a']*c['template_count'] for c in out),**counts,
       total_traces=len(alltr),pivot_indices=sum(x[2] for x in alltr),
       max_trace_cols=max(x[1] for x in alltr))
    expected={"profiles":107,"templates":231,"core_checks":1380,"mixed_checks":231,"radial_checks":2807,"windows":1581,"torus_groups":691,"total_traces":8502,"pivot_indices":102449,"max_trace_cols":176}
    assert stats==expected,(stats,expected)
    path=HERE/'residual_trace.json'
    path.write_text(json.dumps(dict(stats=stats,profiles=out),separators=(',',':'))+'\n')
    print('ALL_OK',stats,'bytes',path.stat().st_size,'sec',perf_counter()-st,flush=True)
if __name__=='__main__':main()
