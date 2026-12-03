from collections import Counter
from random import Random
import json

def params(a,b,c):
 h=a+b-2; r=(a*b*c+h+c-1)//(h+c); return h,r,r-c,a*b-r-h

def pack(a,b,t,sizes):
 for H,W in [(a-t,b-t),(b-t,a-t)]:
  shelves=[]
  for s in sorted(sizes,reverse=True):
   if s>H or s>W:break
   for j,(ht,used) in enumerate(shelves):
    if used+s<=W:shelves[j]=(ht,used+s);break
   else:
    shelves.append((s,s))
    if sum(z[0] for z in shelves)>H:break
  else:return True
 return False

def plan(a,b,c,trials=6):
 h,r,k,d=params(a,b,c);q,B=divmod(k,c);ns=[q+1]*B+[q]*(c-B)
 need=[max(0,d-n*(h-n-1)) for n in ns]
 if max(ns)+1>min(a,b) or sum((x+1)//2 for x in need)>sum(n*(n+1)//2 for n in ns):return None
 tokens=[(s,l) for s,n in enumerate(ns) for l in range(1,n+1)];rng=Random(a*100000+b*100+c)
 for trial in range(trials):
  rem=[(x+1)//2 for x in need];inc=[{} for n in ns];edges=[];order=tokens[:];rng.shuffle(order);order.sort(key=lambda x:-x[1] if trial%2==0 else x[0])
  for s,l in order:
   if not any(rem):break
   opts=[]
   for i in sorted(range(c),key=lambda i:(rem[i]<l,-rem[i],s not in inc[i])):
    if i==s or rem[i]==0:continue
    z=inc[i].copy();z[s]=max(z.get(s,0),l+1)
    if pack(a,b,ns[i]+1,z.values()):opts.append((i,z));break
   if opts:
    i,z=opts[0];inc[i]=z;rem[i]=max(0,rem[i]-l);edges.append((s,l,i))
  if not any(rem):return ns,edges,need
 return None

def check(a,b,c,P):
 h,r,k,d=params(a,b,c);ns,edges,need=P
 assert len(ns)==c and sum(ns)==k and all(0<=n<min(a,b) for n in ns)
 assert need==[max(0,d-n*(h-n-1)) for n in ns]
 assert len({(s,l) for s,l,i in edges})==len(edges)
 inc=[{} for _ in ns];counts=[0]*c
 for s,l,i in edges:
  assert s!=i and 1<=l<=ns[s];counts[i]+=2*l;inc[i][s]=max(inc[i].get(s,0),l+1)
 assert all(counts[i]>=need[i] and pack(a,b,ns[i]+1,inc[i].values()) for i in range(c))

def scan():
 counts=Counter();examples=[];perfect=[]
 for a in range(5,14):
  for b in range(a,23):
   for c in range(b,(a-1)*(b-1)+1):
    h,r,k,d=params(a,b,c)
    if d<h:continue
    q,w=divmod(d,h)
    if not w:continue
    L=(2*d+h-1)//h;J=next(j for j in range(1,a) if j*(h-j-1)>=d)
    if L+2<=a and (c//2)*L+c%2*J<=k:continue
    counts['tested']+=1
    P=plan(a,b,c,3)
    if P:
     check(a,b,c,P);counts['pass']+=1
     if len(examples)<10:examples.append((a,b,c,r,d,k))
     if r*(h+c)==a*b*c:
      counts['perfect']+=1
      if len(perfect)<10:perfect.append((a,b,c,r,d,k))
 print('SCAN',dict(counts),'examples',examples,'perfect',perfect,flush=True)
 selected=[tuple(z[:3]) for z in examples[:4]+perfect[:4]]
 with open('plans.json','w') as f:json.dump({','.join(map(str,z)):plan(*z,3) for z in selected},f,indent=1)
if __name__=='__main__':scan()
