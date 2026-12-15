import json
from math import gcd
a,b,c=20,72,131
L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r
s=6;t=s+1;J=t*L-E;W=s*(s-1);H=J-W;q,R=divmod(L,J);u=t*c-r;v=c-u
assert q==2 and R==2 and J==44 and r==854
assert J-R<=q*W and R<J-W and gcd(L,J)<J-W
groups=[];pos=0
for i in range(c):
 z=s+(i>=u); groups.append(list(range(pos,pos+z)));pos+=z
assert pos==r
heavy=(u*R+J-1)//J
l=[q if i<heavy else q-1 for i in range(u)]
assignment=[];k=u
for cnt in l:assignment.append(list(range(k,k+cnt)));k+=cnt
assert k<=c
demand=[L-(cnt+1)*H for cnt in l]
assert all(x%2==0 and x>=W for x in demand)
step=[[] for i in range(c)]
off=0
for i,d in enumerate(demand):
 while d:
    w=min(d,W-off%W)
    step[off//W].append((i,w))
    d-=w;off+=w
assert off<=c*W
src=[-1]*c
def match(i,seen):
 forbidden={k for k,w in step[i]}
 for j in range(c):
    if j in forbidden or j in seen:continue
    seen.add(j)
    if src[j]<0 or match(src[j],seen):
       src[j]=i;return True
 return False
for i in range(c): assert match(i,set())
packets=[[] for i in range(u)]
for g,i in enumerate(src):
 if not step[i]:continue
 i0,w=step[i][0];rem=w//2;picked=set()
 for p in range(s-1,0,-1):
    if p<=rem:picked.add(p);rem-=p
 assert rem==0
 for p in picked:packets[i0].append((g,p))
 if len(step[i])==2:
    i1,w1=step[i][1];assert w+w1==W
    for p in set(range(1,s))-picked:packets[i1].append((g,p))
assert all(sum(2*p for _,p in packs)==d for packs,d in zip(packets,demand))
print(json.dumps(dict(a=a,b=b,c=c,r=r,s=s,groups=groups,assignment=assignment,packets=packets,u=u)))
