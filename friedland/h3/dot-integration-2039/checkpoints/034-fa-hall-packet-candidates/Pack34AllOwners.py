"""Consume fixed bad-owner variable packet witnesses and derive explicit old
fixed 2d+1 masks on good owners. Every local shape rechecked independently.
No geometry or Lean acceptance asserted."""
import csv,json,pathlib,collections
P=pathlib.Path(__file__).resolve().parent
raw={}
for l in (P/'FA-Hall738-paper-candidates.tsv').read_text().splitlines()[1:]:
 p=json.loads(l.split('\t')[-1]);raw[(p['a'],p['b'],p['c'],p['r'])]=p
data=list(csv.reader(open(P/'FA-Flow38-variable-packets.tsv'),delimiter='\t'))[1:]
def groups(n,d):
 if not n:return []
 if n<d+1:return None
 k=n//(d+1);q,s=divmod(n,k)
 out=[q+1]*s+[q]*(k-s)
 assert sum(out)==n and all(d+1<=x<=2*d+1 for x in out)
 return out
def fullmask(d,z):
 # Fixed old p=2d+1, q=d weights: even 2d..2 and odd 2d-1..1.
 p=2*d+1;q=d;k=d+1
 w=[k+d+1-2*j for j in range(1,d+1)]+[d+q+1-2*h for h in range(1,q+1)]
 vals={0:0}
 for i,x in enumerate(w):
  for s,mask in list(vals.items()):vals.setdefault(s+x,mask|(1<<i))
 assert len(vals)==d*p+1
 return dict(p=p,k=k,q=q,y=z,mask=str(vals[z]),weights=w)
def old_plan(M,d,y):
 p=2*d+1
 for B in range(M-p+1):
  A=M-p-B
  X=groups(A,d);Y=groups(B,d)
  z=y-d*B
  if X is not None and Y is not None and 0<=z<=d*p:
   return dict(A=X,B=Y,special=fullmask(d,z))
 raise RuntimeError(('old plan impossible',M,d,y))
def verify(v):
 d,M,y,lA,lB,A,B=v['d'],v['M'],v['y'],v['lA'],v['lB'],v['A'],v['B']
 assert d>0 and all(d+1<=n<=lA for n in A) and all(d+1<=n<=lB for n in B)
 S=v['special']
 if S is None:p=q=mask=sel=tot=0
 else:
  p,q,mask=S['p'],S['q'],int(S['mask']);k=p-q
  assert d+2<=p<=min(lA,lB) and d+1<=k and 0<=q<=d and mask<1<<(d+q)
  w=[k+d+1-2*j for j in range(1,d+1)]+[d+q+1-2*h for h in range(1,q+1)]
  assert w==S['weights']
  sel=sum(x for j,x in enumerate(w)if mask>>j&1);tot=sum(w)
  assert sel==S['y'] and tot==d*p
 assert sum(A)+sum(B)+p==M
 assert sel<=tot and d*sum(B)+sel==y
 # Minimum physical capacity needed, plan can monotonically reuse larger slots.
 ea=max([p,*A]);eb=max([p,*B])
 assert ea<=lA and eb<=lB
 return (d,M,ea,eb,y,tuple(A),tuple(B),p,q,mask)
seen={};formats=[];cnt=collections.Counter()
for row in data:
 a,b,c,r,H,lo,hi=map(int,row[:7]);assert lo<=H<=hi
 p=raw[(a,b,c,r)];S,Z,d,M,ell=p['S'],p['Z'],p['d'],p['M'],p['ell'];entries={x['owner']:x for x in json.loads(row[7])}
 pref=0;ids=[]
 for i in range(a):
  pref+=S[i]-Z[(i+2)%a];y=pref+H
  assert 0<=y<=S[i]
  lA,lB=ell[(i+2)%a],ell[(i+3)%a]
  if i in entries:
   v=entries[i];assert v['y']==y;cnt['variable']+=1
  else:
   assert M[i]>=3*d[i]+2
   v=dict(owner=i,M=M[i],d=d[i],y=y,lA=lA,lB=lB,**old_plan(M[i],d[i],y));cnt['old']+=1
  key=verify(v)
  if key not in seen:seen[key]=len(seen)
  ids.append([seen[key],lA,lB])
 assert pref==0
 formats.append(dict(a=a,b=b,c=c,r=r,H=H,plans=ids))
plans=[None]*len(seen)
for k,i in seen.items():plans[i]=k
(P/'FA-Packet34-unique-plans.json').write_text(json.dumps(plans,separators=(',',':')))
(P/'FA-Packet34-format-owners.json').write_text(json.dumps(formats,separators=(',',':')))
print(json.dumps(dict(formats=len(formats),ownerInstances=sum(cnt.values()),counts=dict(cnt),distinctPlans=len(plans),maxMaskBits=max(x[-1].bit_length() for x in plans)),indent=2))
