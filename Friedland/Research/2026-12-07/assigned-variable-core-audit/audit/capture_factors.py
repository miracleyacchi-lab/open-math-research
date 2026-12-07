"""Capture the actual factors used by the original exact Schur-complement checks.

The profiler copies returned local arrays; it does not change the verified functions.
The resulting text is consumed by an independent literal-Jacobian implementation.
"""
from pathlib import Path
import contextlib, hashlib, json, sys
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'previous/dynamic_quota'
sys.path[:0]=[str(SOURCE),str(SOURCE/'deps')]
import check, near_small, actual_block, verify

OUT=ROOT/'audit/literal'; OUT.mkdir(exist_ok=True)

def capture(kind,d,m,p):
    trace=[]
    def profiler(frame,event,arg):
        if event=='return' and frame.f_code in (actual_block.block.__code__, verify.block.__code__) and arg is not None:
            values=frame.f_locals
            trace.append({name:np.array(values[name],copy=True) for name in ('P','Z','U','V','tau','lam','amp')})
        return profiler
    tag=f'{kind}_{2*(d+1)}_{m}_{p}'
    with (OUT/(tag+'_compressed.log')).open('w') as stream, contextlib.redirect_stdout(stream):
        sys.setprofile(profiler)
        try:
            if kind=='near':near_small.run(d//3,p)
            else:check.verify(d,m,p)
        finally:sys.setprofile(None)
    s=d+1;a=2*s;W=sum(z['P'].shape[1] for z in trace);h=m-W
    assert trace and h>0
    lam=trace[0]['lam'];amp=trace[0]['amp'];k=lam.shape[1]
    assert all(np.array_equal(z['lam'],lam) and np.array_equal(z['amp'],amp) for z in trace)
    assert k<=h
    factors=[];offset=0
    for block in trace:
        B=block['P'].shape[1]
        for i in range(s):
            for t in range(B):
                x=np.zeros(a,np.int64);x[2*i]=1;x[2*i+1]=block['tau'][i,t]
                y=np.zeros(m,np.int64);z=np.zeros(m,np.int64)
                y[offset:offset+B]=block['P'][i,:,t];z[offset:offset+B]=block['Z'][i,:,t]
                y[W:]=block['U'][i,t];z[W:]=block['V'][i,t]
                factors.append((x,y,z))
        offset+=B
    for l in range(k):
        x=np.zeros(a,np.int64);x[::2]=amp[:,l]%p;x[1::2]=amp[:,l]*lam[:,l]%p
        y=np.zeros(m,np.int64);z=np.zeros(m,np.int64);y[W+l]=z[W+l]=1
        factors.append((x,y,z))
    r=len(factors);assert r==(a*m*m+a+2*m-3)//(a+2*m-2)
    assert r==s*W+k
    slopes=[[int(b['tau'][i,t]) for b in trace for t in range(b['tau'].shape[1])] for i in range(s)]
    assert all(len(set(row))==W for row in slopes)
    assert all(np.max(v)<2*a*m*m+1 for triple in factors for v in triple)
    data=f'{a} {m} {r} {p}\n'+''.join(' '.join(map(str,np.concatenate(t)))+'\n' for t in factors)
    dest=OUT/(tag+'.txt');dest.write_text(data)
    result=dict(tag=tag,a=a,m=m,r=r,p=p,h=h,k=k,W=W,sha256=hashlib.sha256(data.encode()).hexdigest())
    print(json.dumps(result),flush=True)
    return result

if __name__=='__main__':
    results=[]
    for p in (1009,1013):
        for kind,d,m in [('near',3,9),('dynamic',5,15),('near',6,15)]:
            results.append(capture(kind,d,m,p))
    results.append(capture('dynamic',7,21,1009))
    (OUT/'manifest.json').write_text(json.dumps(results,indent=2)+'\n')
