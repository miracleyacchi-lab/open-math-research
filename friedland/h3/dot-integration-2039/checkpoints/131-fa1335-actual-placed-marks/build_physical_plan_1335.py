import json,hashlib
from pathlib import Path
W=Path(__file__).resolve().parent
p=W.parent/'h3-dot-fa-window/FA-FullPacketSeat-13-13-35-101.json'
raw=p.read_bytes(); assert hashlib.sha256(raw).hexdigest()=='b2cef26665ee904ae8fb5c376d5597737266f0bbb19ed11afa6fa31a53bd69ea'
X=json.loads(raw);a,b,c,r=(X[k] for k in ('a','b','c','r')); os=X['owners']; rs=X['receivers']
assert len(os)==a and [o['owner'] for o in os]==list(range(a))
N=1+max(g['k'] for o in os for g in o['groups'])
P=1+max(max(o['d'],g['q']) for o in os for g in o['groups'])
labels=[None]*r; groups=[]; pairs=[]; transfers=[]
for own in os:
 i,M,d,start=(own[k] for k in ('owner','M','d','start'))
 assert M+(os[(i+1)%a]['M'])==b+d
 for g in own['groups']:
  k,q,bit=(g[n] for n in ('k','q','mask')); n=k+q
  assert d+1<=k and 0<=q<=d and n==len(g['labels'])
  gi=len(groups); group=dict(g,globalGroup=gi,owner=i,d=d); groups.append(group)
  for pos,t in enumerate(g['labels']):
   assert labels[t] is None and t==start+g['ownerPositions'][pos]
   main=pos<k
   j=pos+1 if main else pos-k+1
   α=N*(q+1)+j if main else N*j
   β=N*P*q+k-j if main else N*P*(q-j)
   bitidx=pos if main and pos<d else d+(pos-k) if not main else None
   direction=g['sendB'] if bitidx is not None and ((bit>>bitidx)&1) else g['sendA']
   labels[t]=dict(label=t,owner=i,ownerPos=t-start,group=gi,pos=pos,main=main,ordinal=j,alpha=α,beta=β,direction=direction)
assert all(t is not None for t in labels)
for o in os:
 owner,st,M,d=(o[k] for k in ('owner','start','M','d')); nxt=os[(owner+1)%a]
 assert [labels[t]['owner'] for t in range(st,st+M)]==[owner]*M
 for u in range(st,st+M):
  el=labels[u];g=groups[el['group']];k,q,mask=(g[n] for n in ('k','q','mask'))
  assert g['labels'][el['pos']]==u and el['owner']==owner
  main=el['main']; pos=el['pos']; h=pos-k
  picked=[g['labels'][w if w<pos else w+1] if main else g['labels'][k+w if w<h else w-h] for w in range(d)]
  assert len(set(picked))==d and u not in picked
  complement=[t for t in range(st,st+M) if t not in picked]
  basis=complement+list(range(nxt['start'],nxt['start']+nxt['M']))
  assert len(basis)==b and len(set(basis))==b and len(complement)==b-nxt['M']
  E=[t-st for t in complement+picked]; assert sorted(E)==list(range(M))
  for w,t in enumerate(picked):
   tl=labels[t]; combo=(not main and w>=h)
   bitidx=min(w,pos) if main else d+min(w,h)
   dest=g['sendB'] if (mask>>bitidx)&1 else g['sendA']
   assert dest not in (owner,(owner+1)%a)
   A=min(el['alpha'],tl['alpha']); B=min(el['beta'],tl['beta'])
   sign=1 if combo else -1
   maskOwner=[x-st for x in g['labels'][:k]] if combo else [t-st]
   tr=dict(p=len(transfers),owner=owner,eval=u,evalPos=u-st,source=t,sel=w,picked=picked,basis=basis,src=[z<len(complement) for z in range(b)],E=E,dest=dest,A=A,B=B,sign=sign,combo=combo,maskOwner=maskOwner)
   transfers.append(tr)
G=1+max(tr['A'] for tr in transfers)
# Assert all actual cofactor support (including the masked diagonal) satisfies exact scalar isolation.
tested=0
for tr in transfers:
 el=labels[tr['eval']]; d=tr['dest']; own=tr['owner']
 for j in [tr['source']]+[x for x,s in zip(tr['basis'],tr['src']) if s]:
  q=labels[j]; tested+=1
  assert q['owner']==own
  lead=([0]*a)
  if j==tr['eval']: pass
  elif el['group']!=q['group']:
   assert tr['A']<tr['B']+G+min(q['alpha'],el['alpha'])
  else:
   assert q['beta']!=el['beta'] and q['alpha']!=el['alpha']
   lhs=tr['A']+min(q['beta'],el['beta']);rhs=tr['B']+min(q['alpha'],el['alpha'])
   assert lhs<=rhs
   if lhs==rhs:
    dn=1 if q['beta']<el['beta'] else -1
    nv=q['direction'] if q['alpha']<el['alpha'] else el['direction']
    ns=1 if q['alpha']<el['alpha'] else -1
    if nv not in (own,(own+1)%a): lead[nv]=ns*dn
  expected=[0]*a
  if (j-os[own]['start']) in tr['maskOwner']:
   expected[d]=tr['sign']
  assert lead==expected,(tr,j,q,lead,expected)
# Retain every physical row used at every seat. Each actual eval mark appears once as ordinary and sent arms share that seat.
by_eval_dest={}
for tr in transfers: by_eval_dest.setdefault((tr['eval'],tr['dest']),[]).append(tr)
receiverData=[]
for g,R in enumerate(rs):
 assert g==R['receiver']
 fixed=set(R['fixed']); outside=set(R['reserved'])|set(R['filler'])
 assert len(outside)==len(R['reserved'])+len(R['filler']) and fixed.isdisjoint(outside)
 byOwnerSeat=[[[] for _ in R['seats']] for __ in os]
 seatOf={}
 for S in R['seats']:
  j=S['seat']; assert S['final']==R['K']
  for t in S['filler']:
   i=labels[t]['owner']; assert i not in (g,(g-1)%a)
   assert t not in seatOf
   seatOf[t]=j
   byOwnerSeat[i][j].append(dict(kind='ordinary',eval=t,pivot=labels[t]['ownerPos']))
  for mark in S['groups']:
   t=mark['label']; i=labels[t]['owner']; assert i not in (g,(g-1)%a)
   assert t not in seatOf
   seatOf[t]=j
   byOwnerSeat[i][j].append(dict(kind='ordinary',eval=t,pivot=labels[t]['ownerPos']))
   ts=by_eval_dest.get((t,g),[])
   assert len(ts)==mark['arms']
   for tr in ts:
    byOwnerSeat[i][j].append(dict(kind='transfer',eval=t,p=tr['p'],pivot=labels[tr['source']]['ownerPos']))
  assert sum(len(byOwnerSeat[i][j]) for i in range(a))==R['K']
 for i in range(a):
  for j,rows in enumerate(byOwnerSeat[i]):
   pivots=[v['pivot'] for v in rows]
   assert len(set(pivots))==len(rows)
   for row in rows:
    if row['kind']=='transfer' and transfers[row['p']]['combo']:
     tr=transfers[row['p']]; picked=set(t-os[i]['start'] for t in tr['picked'])
     assert row['pivot'] in tr['maskOwner']
     assert all(t in picked for t in pivots if t in tr['maskOwner'])
 receiverData.append(dict(receiver=g,fixed=R['fixed'],K=R['K'],ell=R['ell'],placed=sorted(outside),seatOf=seatOf,byOwnerSeat=byOwnerSeat))
out=dict(a=a,b=b,c=c,r=r,N=N,P=P,G=G,sourceSHA=hashlib.sha256(raw).hexdigest(),
 labels=labels,groups=groups,transfers=transfers,receivers=receiverData,
 status='Exact arithmetic planning data only. No matrix rank, no actual GridSpan or true FA guard claimed.')
data=json.dumps(out,ensure_ascii=False,separators=(',',':')).encode()
f=W/'FA-PhysicalPlan-13-13-35-101.json';f.write_bytes(data)
print('N,P,G',N,P,G,'groups',len(groups),'transfer columns',len(transfers),'actual support checks',tested,'receivers',len(receiverData),'JSON bytes',len(data),'SHA',hashlib.sha256(data).hexdigest())
