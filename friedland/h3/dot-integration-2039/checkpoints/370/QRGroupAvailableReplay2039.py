"""Replay the exact finite structural predicate corresponding to QRGroupAvailable2039.
No matrix rank, inverse, numerical search, or proof acceptance.
"""
import json
from pathlib import Path
D=Path(__file__).resolve().parent
plans=json.loads((D/"QRDistinctGroupPlan2039.json").read_text())
count={"rows":0,"groups":0,"goodCells":0,"assigned":0,"privateRow":0,"leaderLast":0,"privateTargetCol":0}
out=[]
for z in plans:
    a,k,n,H,s,m,G,t,same=z['p']; assert not same
    Us=[(i,j) for i in range(k,a) for j in range(s,n)]
    P=[(i,j,i) for i in range(k) for j in range(s,n)]+[(i,0,0) for i in range(k,a) if s]
    Q=[p for p in P if t and p[2]==1]
    assignment={u:None for u in Us}
    group=[]
    for j,gs in enumerate(z['columns']):
        for g in gs:
            assert all(0<=i<a for i in g['bottom']+g['topUnique'])
            idx=len(group)
            if g['markedCol']:
                assert s and j==0 and len(g['bottom'])==1 and g['bottom'][0]>=k
                support=set(g['bottom']); bottom=[]
                accessibleRows=support|{0}
            else:
                assert j>=s
                support=set(g['topUnique'])|({g['topShared']} if g['topShared'] is not None else set())
                assert all(0<=i<k for i in support)
                bottom=g['bottom']; assert len(set(bottom))==len(bottom) and all(k<=i<a for i in bottom)
                for i in bottom:
                    assert assignment[i,j] is None; assignment[i,j]=idx
                accessibleRows=support|set(bottom)
            good={(i,v) for i in accessibleRows for v in range(m)}
            if t and 1 in g['topUnique']:good|={(i,0) for i in range(a)}
            group.append({'col':j,'support':support,'good':good})
    assert len(Us)+len(group)==a*n-H-s
    for (i,j),g in assignment.items():
        if g is not None: assert group[g]['col']==j
        for h in group:
            if h['col']==j: assert i not in h['support']
    for i,j in Us: assert all((x,y)!=(i,j) for x,y,_ in P)
    unique={}
    for p0 in P:
        owners=[g for g,h in enumerate(group) if p0[0] in h['support'] and p0[1]==h['col']]
        if len(owners)==1:unique[p0]=owners[0]
    for g,h in enumerate(group):
        availablePrivRows={p0[2] for p0 in P if unique.get(p0)==g}
        availableAssignedRows={u[0] for u,h0 in assignment.items() if h0==g}
        for i,j in h['good']:
            if i in availableAssignedRows: kind='assigned'
            elif i in availablePrivRows:kind='privateRow'
            elif i in h['support'] and h['support']-{i}<=availablePrivRows:kind='leaderLast'
            elif j==0 and any(unique.get(q0)==g for q0 in Q):kind='privateTargetCol'
            else: raise AssertionError((z['p'],g,i,j))
            count[kind]+=1;count['goodCells']+=1
        fixed={(1,0)} if t else set()
        outside=a*m-len(h['good']|fixed)
        assert outside<=a*m-G-t
        count['groups']+=1
    out.append({"bankIndex":z["index"],"groups":len(group),"ordinary":a*n-H-s,"free":len(Us),"marked":s,"goodCells":sum(len(h['good']) for h in group)})
    count['rows']+=1
assert count['rows']==506 and count['groups']==2478
res={"status":"Arithmetic structural replay only; Lean soundness and literal checked gate still pending","counts":count,"rows":out}
(D/"QRGroupAvailableReplay2039.json").write_text(json.dumps(res,separators=(',',':'))+'\n')
print(count)
