#!/usr/bin/env python3
"""Reconstruct the exact seat at fixed W186 chart orders, without a rank test."""
import hashlib,json,struct,sys
from pathlib import Path
source=Path(sys.argv[1] if len(sys.argv)>1 else '/tmp/h3-paired-general186/two')
read=lambda name: json.loads((source/name).read_bytes())
archive=read('ExactSeat36Modular.json')
arch_ge=read('Pinned17128Geometry.json')
seat=read('Seat36Geometry.json')
assert arch_ge['receivers'][1]['slots'][36]==seat
p=archive['prime']
assert p==65521 and archive['seed']==1
counts=arch_ge['owner_counts']
start=[sum(counts[:i]) for i in range(18)]
assert start[-1]==722
labels=[*range(84),*range(539,548),*range(637,722)]
assert len(labels)==178
y={i:[pow(48271,71*i+j+1,2147483647)%p for j in range(71)] for i in labels}
M=lambda a: list(map(list,zip(*a)))
I=lambda n: [[int(i==j) for j in range(n)] for i in range(n)]
mul=lambda a,b: [[sum(x*z for x,z in zip(r,c))%p for c in M(b)] for r in a]
scale=lambda s,a:[[s*v%p for v in row] for row in a]
select=lambda a,inds:[a[i] for i in inds]
labelsread=set()
def raw(ids):
    labelsread.update(ids)
    return [y[i] for i in ids]
def owner(i):return list(range(start[i],start[i+1]))
def inverse(piv):
    n=len(piv)
    w=[r+e for r,e in zip(piv,I(n))]
    for i in range(n):
        j=next(j for j in range(i,n) if w[j][i])
        w[i],w[j]=w[j],w[i]
        w[i]=scale(pow(w[i][i],-1,p),[w[i]])[0]
        for j in range(n):
            if j==i:continue
            x=w[j][i]
            w[j]=[(a-x*b)%p for a,b in zip(w[j],w[i])]
    R=[r[n:] for r in w]
    assert mul(piv,R)==I(n)
    return R
charts={}
def chart(name,a,order):
    n=len(a); w=len(a[0]); k=w-n
    assert order['pivots']==list(range(n)) and order['free']==list(range(n,w))
    piv=[r[:n] for r in a]; B=[r[n:] for r in a]
    R=inverse(piv)
    top=scale(-1,mul(R,B)); F=top+I(k)
    assert mul(a,F)==[[0]*k for _ in range(n)]
    assert F[n:]==I(k)
    charts[name]=dict(n=n,w=w,k=k,A=a,pivotInverse=R,U=top)
    return F
q=chart('receiver',raw(owner(1)),archive['receiver_chart'])
rows=[]; normalizedTickets=[]
scale_rows=[]
for t,order in zip(seat['tickets'],archive['tickets'],strict=True):
    i=t['owner']; j=(i+1)%17
    assert (i,j)==(order['owner'],order['succ'])
    oy=raw(owner(i)); C=t['combination']
    ij=lambda a:[c-start[i] for c in a]
    q1=chart(f'successor{i}',raw(owner(j)),order['successor_chart'])
    W=chart(f'donor{i}',M(mul(oy,q1)),order['donor_chart'])
    T=chart(f'tail{i}',select(W,ij(C['earlier'])),order['tail_chart'])
    combos=mul(M(mul(select(W,ij(C['core'])),T)),raw(C['core']))
    assert len(combos)==C['dimension']
    pure=raw([t['eval'],*t['pure']])
    rows+=pure+combos
    scale_rows += [1]*len(pure)+[order['donor_chart']['det']*order['tail_chart']['det']%p]*len(combos)
    normalizedTickets.append(combos)
completion=raw(seat['completion'])
rows+=completion
scale_rows += [1]*len(completion)
assert labelsread==set(labels)
assert [(i,d) for i,d in enumerate(scale_rows) if d!=1]==[(8,37381),(9,37381),(10,37381),(19,58054)]
seatNorm=mul(rows,q)
pivot=archive['receiver_chart']['det']
scaled=[scale(d*pivot,[row])[0] for row,d in zip(seatNorm,scale_rows,strict=True)]
assert len(scaled)==29 and scaled==archive['matrix']
assert hashlib.sha256(b''.join(struct.pack('<q',x) for row in scaled for x in row)).hexdigest()==archive['sha256']
def dump(name,data):
    Path(name).write_text(json.dumps(data,separators=(',',':'))+'\n')
dump('Seat36Normalized188.json',dict(prime=p,rawIntervals=[[0,84],[539,548],[637,722]],rawRows=list(y.values()),charts=charts,normalizedTickets=normalizedTickets,normalizedRows=rows,normalizedSeat=seatNorm,scaleRows=scale_rows,scaleGlobal=pivot))
print('Verified 7 normalized kernels, pivot right inverses, and exact ordered free blocks.')
print(f'Exact raw dependencies {len(labelsread)}/722; archived entries matched 841/841, SHA256 {archive["sha256"]}.')
print('No recomputation of archived seat rank or claim of geometric readback.')
