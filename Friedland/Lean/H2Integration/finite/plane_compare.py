"""Reconstruct the 157 local tables as outer products of short factors.
External comparison to the archived pivot inputs. No Lean status is inferred.
"""
from emit_rows import HERE,decode,templates,matrices,digest,sha
import numpy as np
import json, argparse, hashlib
from pathlib import Path

def split(a,h,k,pure,marks,indices):
    u=len(indices)
    H=h+2
    L=a+2*H
    x=np.zeros((u,a),dtype=np.int64)
    y=np.zeros((u,H),dtype=np.int64)
    z=np.zeros((u,H),dtype=np.int64)
    for s,j in enumerate(indices):
        if j<a*L:
            t,v=divmod(j,L)
            x[s],y[s],z[s]=np.split(pure[t],[a,a+H])
            if v<a:
                x[s]=0
                x[s,v]=1
            elif v<a+H:
                y[s]=0
                y[s,v-a]=1
            else:
                z[s]=0
                z[s,v-a-H]=1
        else:
            t,v=divmod(j-a*L,4)
            assert t<k
            x[s]=marks[t,:a]
            if v<2:
                y[s,v]=1
                z[s,2:]=marks[t,a+h:]
            else:
                y[s,2:]=marks[t,a:a+h]
                z[s,v-2]=1
    yz=y[:,:,None]*z[:,None,:]%1009
    out=np.concatenate([yz[:,:2,:].reshape(u,-1),yz[:,2:,:2].reshape(u,-1)],axis=1)
    center=yz[:,2:,2:].reshape(u,-1)
    return x,out,center

def compare(rec,prior):
    c=rec['case']
    a,h,k,b=(c[key] for key in ('a','h','k','border'))
    marks,pure,_=templates(c)
    count=terms=length=0
    digest_all=hashlib.sha256()
    for tab,p,j,M,record,t in zip(pure,rec['p'],rec['j'],matrices(a,h,k,marks,pure),prior['borders'],range(c['templates']),strict=True):
        assert len(p)==b and len(j)==c['d'] and digest(M[p,:b])==record[1]
        for idx in [p,j]:
            x,y,z=split(a,h,k,tab,marks,idx)
            assert y.shape[1]*a==b and z.shape[1]==h*h
            for plane,ref in [(y,M[idx,:b]),(z,M[idx,b:])]:
                raw=(x[:,:,None]*plane[:,None,:]).reshape(len(idx),-1)
                assert (raw%1009==ref).all()
                assert (raw//1009<=1023).all()
                count+=raw.size
                terms+=x.size+plane.size
                length+=len(idx)
                for ar in (x,plane):
                    digest_all.update(ar.astype('<u2').tobytes())
    return dict(templates=c['templates'],entries=count,factor_entries=terms,panels=length,
                factors_sha256=digest_all.hexdigest())

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path)
    args=p.parse_args()
    data=(HERE/'templates61.json').read_bytes()
    cert=json.loads(data)
    inv=json.loads((HERE.parent/'records/integration/inverses61.json').read_bytes())
    assert sha(data)==inv['certificate_file'] and len(cert)==61
    results={key:compare(decode(r),inv['results'][key]) for key,r in cert.items()}
    summary={k:sum(v[k] for v in results.values()) for k in ['templates','entries','factor_entries','panels']}
    assert summary['templates']==157 and summary['entries']==57313883
    out=dict(source=sha(Path(__file__).read_bytes()),templates_sha256=sha(data),
             external_only=True,summary=summary,cases=results)
    args.output.write_text(json.dumps(out,indent=2)+'\n')
    print(summary)

if __name__=='__main__':main()
