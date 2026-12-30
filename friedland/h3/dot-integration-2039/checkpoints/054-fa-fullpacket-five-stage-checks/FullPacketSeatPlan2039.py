#!/usr/bin/env python3
"""Emit one complete owner-level actual V24 packet/seat plan from the
already preserved literal positive candidate, no rank computation/search.
The precise group reservation and exterior labels are explicit.
"""
from pathlib import Path
import json,sys,hashlib
P=Path(__file__).resolve().parent
key=tuple(map(int,sys.argv[1:])) if len(sys.argv)>1 else (13,13,35,101)
fmt=next(x for x in json.loads((P/'FA-Packet34-format-owners.json').read_text()) if tuple(x[k] for k in ['a','b','c','r'])==key)
unique=json.loads((P/'FA-Packet34-unique-plans.json').read_text())
src=None
for row in (P/'FA-Hall738-paper-candidates.tsv').read_text().splitlines()[1:]:
 x=json.loads(row.split('\t')[-1])
 if tuple(x[k] for k in ['a','b','c','r'])==key:src=x;break
assert src is not None and src['nativeCells'] and src['h']==2 and src['s']==2
a,b,c,r=key;owners=[];start=0;pref=0
for i,(ix,lA,lB) in enumerate(fmt['plans']):
 d,M,ea,eb,y,A,B,p,q,mask=unique[ix]
 assert M==src['M'][i] and d==src['d'][i]
 pref+=src['S'][i]-src['Z'][(i+2)%a]
 assert y==pref+fmt['H']
 assert lA==src['ell'][(i+2)%a] and lB==src['ell'][(i+3)%a]
 groups=[];pos=0
 def add(length,k,tail,bits,special):
  global pos
  dB=[]
  for j in range(k):
   dB.append(sum((bits>>h)&1 for h in range(min(j,d)))+max(0,d-j)*((bits>>j)&1 if j<d else 0))
  for j in range(tail):dB.append(sum((bits>>(d+h))&1 for h in range(j))+(d-j)*((bits>>(d+j))&1))
  assert len(dB)==length and all(0<=v<=d for v in dB)
  labels=list(range(start+pos,start+pos+length))
  groups.append(dict(group=len(groups),length=length,k=k,q=tail,mask=bits,special=special,labels=labels,
    ownerPositions=list(range(pos,pos+length)),armsA=[d-x for x in dB],armsB=dB,sendA=(i+2)%a,sendB=(i+3)%a))
  pos+=length
 for length in A:add(length,length,0,0,False)
 for length in B:add(length,length,0,(1<<d)-1,False)
 if p:add(p,p-q,q,mask,True)
 assert pos==M
 assert sum(sum(g['armsB']) for g in groups)==y
 assert sum(sum(g['armsA']) for g in groups)==d*M-y
 owners.append(dict(owner=i,start=start,M=M,d=d,y=y,planIndex=ix,groups=groups))
 start+=M
assert start==r and pref==0
receivers=[]
for g in range(a):
 fixedA=g;fixedB=(g-1)%a
 fixed=set(range(owners[fixedA]['start'],owners[fixedA]['start']+owners[fixedA]['M']))|set(range(owners[fixedB]['start'],owners[fixedB]['start']+owners[fixedB]['M']))
 outside=set(range(r))-fixed
 N=src['N'][g];K=src['K'][g];ell=src['ell'][g];X=src['X'][g];Z=src['Z'][g]
 assert len(outside)==N
 donorGroups=[]
 for i,side in [((g-3)%a,'B'),((g-2)%a,'A')]:
  for h in owners[i]['groups']:
   arms=h['arms'+side]
   if not any(arms):continue
   assert len(arms)<=ell
   donorGroups.append(dict(owner=i,side=side,group=h['group'],labels=h['labels'],arms=arms,
      maxWeight=max(arms)+1))
 assert sum(sum(d['arms']) for d in donorGroups)==Z
 donorGroups.sort(key=lambda z:(-z['maxWeight'],0 if z['side']=='B' else 1,z['group']))
 loads=[0]*ell;seatRows=[[]for _ in range(ell)];reserved=set();assignments=[]
 for h in donorGroups:
  seats=sorted(range(ell),key=lambda i:(loads[i],i))
  positions=sorted(range(len(h['arms'])),key=lambda j:(-h['arms'][j],j))
  assignment=[None]*len(positions)
  for seat,pos in zip(seats,positions):
   label=h['labels'][pos];arm=h['arms'][pos]
   assert label in outside and label not in reserved
   reserved.add(label);loads[seat]+=1+arm;assert loads[seat]<=K
   seatRows[seat].append(dict(label=label,owner=h['owner'],group=h['group'],position=pos,arms=arm))
   assignment[pos]=seat
  assignments.append(dict(**h,assignment=assignment))
 assert sum(loads)==len(reserved)+Z
 need=K*ell-sum(loads);assert need>=0 and need<=N-len(reserved)
 pool=iter(sorted(outside-reserved));filler=[]
 for j in range(ell):
  fill=[next(pool) for _ in range(K-loads[j])]
  filler+=fill
  seatRows[j]=dict(seat=j,load=loads[j],groups=seatRows[j],filler=fill,final=K)
 assert len(filler)==need and len(set(filler))==need and not reserved.intersection(filler)
 receivers.append(dict(receiver=g,fixed=sorted(fixed),N=N,K=K,ell=ell,X=X,Z=Z,reserved=sorted(reserved),filler=filler,
   unused=sorted(outside-reserved-set(filler)),assignments=assignments,seats=seatRows))
res=dict(a=a,b=b,c=c,r=r,E=src['E'],L=src['L'],H=fmt['H'],nativeCells=True,owners=owners,receivers=receivers,
  caveat='Literal candidate owner/seat arithmetic only, exact current full FA guards unknown, not proven residual/geometry.',sourceSHA=hashlib.sha256((P/'FA-Packet34-format-owners.json').read_bytes()).hexdigest())
name=P/f'FA-FullPacketSeat-{a}-{b}-{c}-{r}.json';name.write_text(json.dumps(res,indent=2)+'\n')
print(name.name,hashlib.sha256(name.read_bytes()).hexdigest(),len(owners),len(receivers),sum(len(x['reserved'])for x in receivers),sum(len(x['filler'])for x in receivers))
