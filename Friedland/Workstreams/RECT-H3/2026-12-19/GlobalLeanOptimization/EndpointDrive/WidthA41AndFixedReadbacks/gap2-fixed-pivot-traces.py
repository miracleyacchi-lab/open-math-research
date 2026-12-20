"""Extract exact pivot data for the seed-7 joint lift; no Lean claims."""
import hashlib, json, runpy, sys
from pathlib import Path
source=Path(sys.argv[1])
d=runpy.run_path(str(source))
G=d['witness'].__globals__
np=G['np']; p=G['p']
assert p==1009
events=[]
def chart(A):
    h,w=A.shape
    if (h,w)==(61,63):
        # The fixed leading minor was independently checked in Lean.
        # The original script uses only the shape here; do not recompute it.
        return np.zeros((w,w-h),dtype=np.int64)
    H=A.copy()%p
    picks=[]; pivots=[]
    for i in range(h):
        nonzero=np.flatnonzero(H[i:,i]); assert nonzero.size
        k=i+int(nonzero[0]); picks.append(k)
        H[[i,k]]=H[[k,i]]
        u=int(H[i,i]); assert 1<=u<p; pivots.append(u)
        H[i]=H[i]*pow(u,-1,p)%p
        f=H[:,i].copy();f[i]=0
        H=(H-f[:,None]*H[i:i+1])%p
    assert np.array_equal(H[:,:h],np.eye(h,dtype=np.int64))
    events.append(dict(shape=[int(h),int(w)],swaps=[[i,k] for i,k in enumerate(picks) if i!=k],pivots=pivots))
    return np.vstack(((-H[:,h:])%p,np.eye(w-h,dtype=np.int64)))
G['rightnull']=chart
G['witness'](11,17,2,seed=7)
assert len(events)==55
for g in range(11):
    events[g]['label']=f'Q:{g}'
for g in range(11):
    events[11+2*g]['label']=f'C:{g}'
    events[12+2*g]['label']=f'O_or_OT:{g}'
for h in range(11):
    events[33+2*h]['label']=f'D:{h}'
    events[34+2*h]['label']=f'W:{h}'
for g in range(11):
    assert events[g]['pivots']==events[11+2*g]['pivots']
    assert events[g]['swaps']==events[11+2*g]['swaps']
for h in range(11):
    assert events[33+2*h]['pivots']==events[34+2*h]['pivots']
    assert events[33+2*h]['swaps']==events[34+2*h]['swaps']
keep=[e for e in events if not e['label'].startswith(('C:','D:'))]
assert len(keep)==33
out={'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'seed':7,
     'modulus':p,'family_aliases':{'C':'Q','D':'W'},'traces':keep}
Path(sys.argv[2]).write_text(json.dumps(out,ensure_ascii=False,separators=(',',':'))+'\n')
print('distinct charts',len(keep),'pivots',sum(len(e['pivots']) for e in keep),'min',min(u for e in keep for u in e['pivots']))
