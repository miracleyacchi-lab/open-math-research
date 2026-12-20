import json
from pathlib import Path
from collections import Counter
src=Path('/tmp/h3-wide-low-audit/g29_25_47_75_all.json')
D=json.loads(src.read_text())
sizes=D['owner_sizes']; starts=[0]
for n in sizes: starts.append(starts[-1]+n)
own={i:a for a in range(75) for i in range(starts[a],starts[a+1])}
def ownerlabels(a):return list(range(starts[a],starts[a+1]))
use={(g,w):tuple(dest) for g,w,dest in D['star_roster']}
route={starts[g+1]-w-1:(g,w,dest) for (g,w),dest in use.items()}
def make(a):
 b=a+1; axes=(a,b); key=f'{a},{b}'; block=D['blocks'][key]
 rr=[block['reduced_recipe'][j] for j in block['cols']]
 by=[[(i,j) for i,j,ds in rr if ds==[d] and i!=j] for d in axes]
 shared=[(i,j) for i,j,ds in rr if ds==list(axes)]
 for i,j,ds in rr:
  assert set(ds)<=set(axes)
  if i!=j:
   c,l=sorted((i,j));g,w,s=route[c]
   assert own[c]==own[l]==g and 0<l-c<=w and list(s)==ds
 for c in range(2):
  assert {(i,j) for i,j,ds in rr if ds==[axes[c]] and i==j}=={(i,i) for i in range(608) if own[i]!=axes[c]}
  center=starts[axes[c]]-5
  assert set(by[c])=={p for j in range(center+1,center+5) for p in ((center,j),(j,center))}
 assert len(rr)==1216 and len(shared)==2 and shared[0]==shared[1][::-1]
 assert all(own[i] not in (a-1,a,b) for i in shared[0])
 ownerL,ownerR=map(ownerlabels,axes)
 L={i:(j,j) for j,i in enumerate(ownerR)}
 R={i:(j,j) for j,i in enumerate(ownerL)}
 star=[starts[a]-5+i for i in range(5)]
 L.update(zip(star,[(4,0),(5,1),(6,2),(7,3),(8,5)],strict=True))
 g,h=sorted(shared[0])
 L.update({g:(0,2),h:(1,3)});R.update({g:(0,2),h:(1,3)})
 aux=min(set(range(608))-set(ownerL)-set(ownerR)-set(star)-{g,h})
 L[aux]=(1,2);R[aux]=(0,3)
 holes=[(0,3),(1,2)]
 for dic,hole in zip([L,R],holes,strict=True): assert hole not in dic.values()
 def cross_cells(dic,pairs):
  return {(dic[i][0],dic[j][1]) for i,j in pairs}
 prv=[(i,j) for i in range(9) for j in range(9)]
 bad=set(R.values())|cross_cells(R,by[1])|{holes[1]}
 R.update(zip(star,[x for x in prv if x not in bad][:5],strict=True))
 balls=[set(d.values())|cross_cells(d,pairs)|{hole} for d,pairs,hole in zip([L,R],by,holes)]
 assert all(len(set(d.values()))==len(d) and len(bs)==len(d)+9 for d,bs in zip([L,R],balls))
 assert all(all(x in prv for x in bs) for bs in balls)
 rem=sorted(set(range(608))-set(ownerL)-set(ownerR)-set(L)-set(R))
 all_cells=[(i,j) for i in range(16) for j in range(38)]
 sides=[[p for p in prv if p not in bs]+[p for p in all_cells if p not in prv] for bs in balls]
 for d,ls in zip([L,R],sides,strict=True):
  assert len(ls)==len(rem)
  d.update(zip(rem,ls,strict=True))
 # Global first/second coordinate supports. With opposite owner frames as
 # coordinates, a shared-private assignment combines two distinct axes.
 def raw_axes(i,t):
  if i in ownerL:return [ownerL.index(i)]
  if i in ownerR:return [9+ownerR.index(i)]
  u,v=L[i][t],R[i][t]
  if u>=9:
   assert u==v
   return [9+u]
  assert v<9
  return sorted([9+u,v])
 X=[raw_axes(i,0) for i in range(608)]; Y=[raw_axes(i,1) for i in range(608)]
 def expand(i,j,slice_):
  return {(u,v) for u in X[i] for v in Y[j]}
 for c,(dic,dest,other,hole) in enumerate(zip([L,R],axes,[ownerR,ownerL],holes,strict=True)):
  ownax=set(range(9*c,9*c+9));idx=[j for j in range(25) if j not in ownax];idy=[j for j in range(47) if j not in ownax]
  reduced={}; full={}
  for i,j,ds in rr:
   if ds!=[dest]:continue
   vals=expand(i,j,dest)
   Z={(idx.index(u),idy.index(v)) for u,v in vals if u not in ownax and v not in ownax}
   assert len(Z)==1; p=next(iter(Z));assert p not in reduced
   assert p==(dic[i][0],dic[j][1])
   reduced[p]=(i,j)
   full[(idx[p[0]],idy[p[1]])]={'col':[i,j],'spill':sorted(vals-{(idx[p[0]],idy[p[1]])})}
  assert set(reduced)==set(all_cells)-{hole}
  assert all(u in ownax or v in ownax for z in full.values() for u,v in z['spill'])
  arm={}
  agents=ownerlabels(dest)
  for n,i in enumerate(agents):
   u=c*9+n
   for v in range(47):arm[u,v]=[i,608+v]
   for t in idx:arm[t,u]=[608+t,i]
  assert len(arm)==567 and len(full)==607 and not(set(arm)&set(full))
  assert set(arm)|set(full)=={(u,v) for u in range(25) for v in range(47)}-{(idx[hole[0]],idy[hole[1]])}
  assert all(own[z[0] if z[0]<608 else z[1]]==dest for z in arm.values())
  assert all((set(expand(i,j,dest)) & {(u,v) for u in idx for v in idy})==
             {(idx[dic[i][0]],idy[dic[j][1]])} for i,j in shared)
  assert (dic[g][0],dic[h][1])==((0,3) if c==0 else (0,3))
  assert (dic[h][0],dic[g][1])==((1,2) if c==0 else (1,2))
  if c==0: recs=[]
  recs.append(dict(axis=dest,arms=[[list(p),arm[p]] for p in sorted(arm)],ordinary=[[list(p),full[p]] for p in sorted(full)],hole=[idx[hole[0]],idy[hole[1]]]))
 return dict(block=key,ownerL=ownerL,ownerR=ownerR,normalL=star,normalR=sorted(set(i for z in by[1] for i in z)),shared=[g,h],aux=aux,rest=rem,rawX=X,rawY=Y,sides=recs)
out=[make(i) for i in range(10,74,2)]
print('PASS',len(out),'paired blocks; literal arms',sum(len(s['arms']) for p in out for s in p['sides']),'ordinary',sum(len(s['ordinary']) for p in out for s in p['sides']),'shared',2*len(out))
(Path(__file__).parent/'audit.json').write_text(json.dumps(out,separators=(',',':'))+'\n')

compact=[{k:p[k] for k in ['block','ownerL','ownerR','normalL','normalR','shared','aux','rest']} for p in out]
roles=lambda p:p['ownerL']+p['ownerR']+p['normalL']+p['shared']+[p['aux']]+p['rest']
def pattern(p):
 l=roles(p); inv={j:i for i,j in enumerate(l)}
 assert sorted(l)==list(range(608))
 enc=lambda c:[inv[z] if z<608 else z for z in c]
 side=[]
 for s in p['sides']:
  side.append(dict(arms=[[q,enc(c)] for q,c in s['arms']],ordinary=[[q,enc(z['col']),z['spill']] for q,z in s['ordinary']],hole=s['hole']))
 return dict(rawX=[p['rawX'][i] for i in l],rawY=[p['rawY'][i] for i in l],sides=side)
shared_pattern=pattern(out[0])
assert all(pattern(p)==shared_pattern for p in out)
(Path(__file__).parent/'patterns.json').write_text(json.dumps(dict(role_order=['left owners','right owners','earlier star five','shared two','aux','remaining labels sorted'],pattern=shared_pattern,blocks=compact),separators=(',',':'))+'\n')
print('PASS identical full physical role profile in all 32 pairs')
