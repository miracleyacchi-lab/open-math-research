import json
from collections import Counter
from try_gate import geom

def matching(slots,available,bans):
 # The finite verifier may use any exact assignment; each selected donor is
 # distinct. Try direct greedy first, then a two-edge exchange.
 free=set(available);assigned={}
 for i in slots:
  j=next((j for j in free if j not in bans[i]),None)
  if j is None:
   j=next(iter(free));k=next(k for k,x in assigned.items() if j not in bans[k] and x not in bans[i])
   assigned[i]=assigned[k];assigned[k]=j
  else:assigned[i]=j
  free.remove(j)
 assert len(set(assigned.values()))==len(assigned) and all(x not in bans[i] for i,x in assigned.items())
 return assigned

def replay(z):
 a,b,c,L,d,n=z;u,q=divmod(n,2);m=u+q;v=c-m
 R=3*c-n;E=a*b-R;sig=R*L-c*E
 assert 4<=a<=b<c<(a-1)*(b-1) and R==(a*b*c+L+c-1)//(L+c) and E==3*(L-2)+d and E<4*(L-3)
 assert geom(a,b,L,d) and R>=L+1 and a>=7
 G=list(range(m,c));succ=lambda i:m+(i-m+1)%v;pred=lambda i:m+(i-m-1)%v
 P=G[0] if not u else None;Q=succ(P) if P is not None else None
 W=[set() for _ in range(m)]+[{1,2} for _ in G]
 if q:W[u]={1}
 O=[set() for i in range(c)];C=[0]*c;bridges=[]
 def ordinary(i,k,j):
  assert i!=j and k in W[i]
  W[i].remove(k);C[j]+=2*k;O[j].add(i)
 def bridge(i,K,x,y):
  assert i not in (x,y) and x!=y and set(K)<=W[i]
  W[i].difference_update(K);C[x]+=sum(K);C[y]+=sum(K);bridges.append((i,tuple(K),x,y))
 h=2 if d>=4 else 0;w=d-2*h;K={1} if w==1 else {2} if w==2 else {1,2} if w==3 else set()
 assert h>=1 if q and not u else True
 if h:
  for i in G:ordinary(i,1 if i==P else 2,succ(i))
 if q:ordinary(u,1,0 if u else Q)
 D=[2*(L-3)+d]*u+([L-4+d] if q else [])+[d]*v
 odd=[i for i in range(m) if (D[i]-C[i])%2]
 H=G[-1] if w and v%2 else None
 mixed=bool(w%2 and H is not None and len(odd)%2)
 if H is not None:
  assert H not in (P,Q)
  ex=(w-1)//2 if mixed else (w+1)//2 if w%2 else w//2
  if ex:ordinary(pred(H),ex,H)
 if w:
  pool=[i for i in G if i!=H];k=len(pool)//2
  assert len(pool)==2*k and k>=6
  pairs=list(zip(pool[:k],pool[k:]))
  assert all(x not in O[y] and y not in O[x] for x,y in pairs)
  available=[i for i in G if i not in (P,H,pred(H) if H is not None else None) and K<=W[i]]
  assert len(available)>=k
  bans={j:{x,y}|O[x]|O[y] for j,(x,y) in enumerate(pairs)}
  for j,i in matching(list(range(k)),available[:k],bans).items():bridge(i,K,*pairs[j])
 # small pairs, mixed target first
 if mixed:
  j=odd.pop()
  i=next(i for i in G if i!=H and 1 in W[i])
  bridge(i,{1},j,H)
 for x,y in zip(odd[::2],odd[1::2]):
  i=next(i for i in G if 1 in W[i]);bridge(i,{1},x,y)
 if len(odd)%2:D[odd[-1]]+=1
 if H is not None and w%2 and not mixed:D[H]+=1
 assert C[m:]==D[m:] and all((D[i]-C[i])%2==0 and D[i]>=C[i] for i in range(m))
 bins=[(D[i]-C[i])//2 for i in range(m)]
 units=[i for i in G if 1 in W[i]];double=[i for i in G if 2 in W[i]]
 waste=len(units)+2*len(double)-sum(bins);assert waste>=0
 bins.append(waste);assert len(units)>=sum(x%2 for x in bins)
 def use(i,k,j):
  bins[j]-=k
  if j<m:ordinary(i,k,j)
 for j in range(m+1):
  if bins[j]%2:use(units.pop(),1,j)
 # remaining bins are even, fill doubles first, then units
 j=0
 while double:
  while bins[j]<2:j+=1
  use(double.pop(),2,j)
 j=0
 while units:
  while bins[j]<1:j+=1
  use(units.pop(),1,j)
 assert not any(bins) and C==D
 assert sum(C)-sum([2*(L-3)+d]*u+([L-4+d] if q else [])+[d]*v)<=sig
 for i,K,x,y in bridges:
  if len(K)==2:
   assert a-3>=4 and b-3>=4 and not O[x] and not O[y] and x>=m and y>=m
  else:assert x not in O[y] or y not in O[x]
 return (d, bool(q),bool(u),sig==0)

if __name__=='__main__':
 cases=json.load(open('cases.json'));cnt=Counter()
 for z in cases:
  if z==[7,23,27,28,3,1]:continue
  cnt[replay(z)]+=1
 print('verified complete allocations',sum(cnt.values()),'profiles',len(cnt),'by residual',dict(Counter({d:sum(v for k,v in cnt.items() if k[0]==d) for d in range(1,6)})))
 print('one remaining literal certificate (7,23,27)')
