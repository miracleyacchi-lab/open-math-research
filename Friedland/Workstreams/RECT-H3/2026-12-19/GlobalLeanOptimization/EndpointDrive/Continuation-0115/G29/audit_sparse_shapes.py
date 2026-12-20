"""Read-only structural cost comparison; this does not compute field ranks."""
from collections import deque
from pathlib import Path
import hashlib,json,sys
sys.setrecursionlimit(5000)
def matching(adj):
    n=len(adj); m=[-1]*n; inv=[-1]*n
    def bfs():
        q=deque(i for i in range(n) if m[i]<0); dist={i:0 for i in q}; done=False
        while q:
            i=q.popleft()
            for j in adj[i]:
                b=inv[j]
                if b<0: done=True
                elif b not in dist: dist[b]=dist[i]+1; q.append(b)
        return dist,done
    def dfs(i,dist):
        for j in adj[i]:
            b=inv[j]
            if b<0 or (dist.get(b)==dist[i]+1 and dfs(b,dist)):
                m[i]=j; inv[j]=i; return True
        del dist[i]
        return False
    while True:
        dist,done=bfs()
        if not done: return m,inv
        for i in list(dist):
            if m[i]<0 and i in dist: dfs(i,dist)
def cc(adj):
    n=len(adj); seen=[False]*n; fin=[]
    def visit(i):
        seen[i]=True
        for j in adj[i]:
            if not seen[j]: visit(j)
        fin.append(i)
    for i in range(n):
        if not seen[i]: visit(i)
    rev=[[] for _ in range(n)]
    for i,row in enumerate(adj):
        for j in row: rev[j].append(i)
    seen=[False]*n; cnt=[]
    def pick(i):
        seen[i]=True
        return 1+sum(pick(j) for j in rev[i] if not seen[j])
    for i in reversed(fin):
        if not seen[i]: cnt.append(pick(i))
    return sorted(cnt,reverse=True)
out=[]
for f in sorted(Path('h3-g29-rehydrate/arithmetic-input').glob('split_*.json')):
    raw=f.read_bytes(); x=json.loads(raw); n=x['n']; a=[[] for _ in range(n)]
    for i,j,v in x['raw_entries']:
        assert 0<=i<n and 0<=j<n and 0<v<1009
        a[i].append(j)
    assert sum(len(set(xs)) for xs in a)==len(x['raw_entries'])
    _,inv=matching(a)
    assert all(v>=0 for v in inv), f
    scc=cc([[inv[j] for j in xs] for xs in a])
    assert sum(scc)==n
    out.append({'source':f.name,'sha256':hashlib.sha256(raw).hexdigest(),
        'n':n,'max_row_degree':max(map(len,a)),'nonzeros':sum(map(len,a)),
        'singleton_pivots_prior':len(x['pivots']), 'matched_support_scc':scc})
print(json.dumps(out,indent=2))
