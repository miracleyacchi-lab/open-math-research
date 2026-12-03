"""Strengthen conditional prefix bounds without a probable-prime assumption.
Use the exact pinned inputs from prefix_tree_20261130.zip. Every rejection
of a potential parent is a compositeness certificate (Fermat witness or
trial divisor); passing a test never asserts primality. Depth d recursively
bounds an arbitrary finite ascending chain, not just its first d vertices.
"""
from pathlib import Path
from hashlib import sha256
import sys
HERE=Path(__file__).resolve().parent
pins={'owner_chain.py':'faf7dece1d23986b8820ac7dc1e2d2a60d01a9cac9383468945c796e98909285','prior_result.json':'2fe21772c2df064e05ea1cac76a21909d795602ee8a52f2cd9eb31f592d68fc1','owner_result.json':'94660766f1aa70078b6a92929f3262214665880cc5820731b873620b843b6a2d'}
for name,digest in pins.items():
    assert sha256((HERE/name).read_bytes()).hexdigest()==digest,name
DEPTH=int(sys.argv[1]) if len(sys.argv)>1 else 4
assert 1<=DEPTH<=8
sys.argv=[str(HERE/'owner_chain.py'),str(HERE/'prior_result.json')]
exec(compile((HERE/'owner_chain.py').read_text().split('upper=bound(B,front,rows,J')[0],str(HERE/'owner_chain.py'),'exec'))
old_path=path
counts={'trial':0,'fermat':0,'retained':0}
@lru_cache(None)
def admissible(n):
    assert n>10000
    if any(n%q==0 for q in small):
        counts['trial']+=1;return False
    if any(pow(b,n-1,n)!=1 for b in (2,3,5,7,11)):
        counts['fermat']+=1;return False
    counts['retained']+=1;return True
@lru_cache(None)
def path_at(p,d):
    if d==0:return F(p+1,p-1)
    z=F(C*p,C*p-2)
    for c in mults:
        if F(c*p,c*p-2)<=z:break
        s=c*p-1
        if admissible(s):z=max(z,path_at(s,d-1))
    return F(p+1,p)*z
@lru_cache(None)
def path(p):
    # Both the old and new bounds hold. Intersect them to ensure no regression.
    return min(old_path(p),path_at(p,DEPTH))
old_tail=tail
tail=[(p,min(w,up(path(p)-1))) for p,w in old_tail if admissible(p)]
assert len(tail)<=len(old_tail)
K=json.loads((HERE/'owner_result.json').read_text());D=json.loads((HERE/'deep_result.json').read_text())
closed={r['path'][0] for r in D['roots'] if r['status']=='closed'}
remaining=set(K['remaining'])-closed;assert len(remaining)==69

lo,hi=L,K['new_cutoff']; assert bound(B,front,rows,hi,A,E)<2
while hi-lo>1:
    mid=(hi+lo)//2
    if bound(B,front,rows,mid,A,E)<2:hi=mid
    else:lo=mid
print('CUTOFF',hi,'OLD',K['new_cutoff'],'NEWLY_EXCLUDED',sorted(r for r in remaining if r>hi),file=sys.stderr)

TARGET=sorted((r for r in remaining if r<=hi),reverse=True)[:5]
LIMIT=1800; DEPTH=12
stats={'nodes':0,'bound_closed':0,'overfull':0,'branch_closed':0,'window':0,'budget':0,'depth':0}
@lru_cache(None)
def added_rows(s):
    assert 2*s*min(front)>M+1
    return tuple((p,u,v,(s,)) for m,u,v in smooth if (p:=m*s-1)<=M and prime(p))

def visit(B,FS,R,N,a,e,path):
    if stats['nodes']>=LIMIT:
        stats['budget']+=1;return dict(path=path,status='budget')
    stats['nodes']+=1
    if B>=2:
        stats['overfull']+=1;return dict(path=path,status='overfull')
    N=max(N,int(B/(2-B)))
    U0=bound(B,FS,R,N,a,e)
    if U0<2:
        stats['bound_closed']+=1;return dict(path=path,status='bound',N=N,upper=str(U0))
    if len(path)>=DEPTH:
        stats['depth']+=1;return dict(path=path,status='depth',N=N)
    if bound(B,FS,R,M,a,e)>=2:
        stats['window']+=1;return dict(path=path,status='window',N=N)
    opts=sorted((p,u,v,Q) for p,u,v,Q in R if N<p<=M and set(Q)<=FS)
    # Find first candidate threshold at which a global contradiction applies.
    # If no such candidate exists, M is sufficient; all candidates are retained.
    l,h=-1,len(opts)
    while h-l>1:
        mid=(l+h)//2
        if bound(B,FS,R,opts[mid][0],a,e)<2:h=mid
        else:l=mid
    hi=opts[h][0] if h<len(opts) else M
    U=bound(B,FS,R,hi,a,e);assert U<2
    children=[]
    for p,u,v,Q in opts[:h+1]:
        child=visit(B*F(p+1,p),FS-set(Q)|{p},R+list(added_rows(p)),p,a+u,e+v,path+[p]);children.append(child)
    closed=all(c['status'] in ('bound','overfull','closed') for c in children)
    if closed:stats['branch_closed']+=1
    return dict(path=path,status='closed' if closed else 'open',N=N,cutoff=hi,cutoff_upper=str(U),children=children)
roots=[]
for r,u,v,Q in rows:
    if r in TARGET:
        roots.append(visit(B*F(r+1,r),front-set(Q)|{r},rows+list(added_rows(r)),r,A+u,E+v,[r]))
print(json.dumps(dict(stats=stats,targets=TARGET,roots=roots),indent=2))
