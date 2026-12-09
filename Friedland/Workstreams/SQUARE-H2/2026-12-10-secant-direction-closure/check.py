import random,itertools,collections
p=1009;rng=random.Random(20261210)
def dot(a,b):return sum(x*y for x,y in zip(a,b))%p
def cross(a,b):return tuple((a[(l+1)%3]*b[(l+2)%3]-a[(l+2)%3]*b[(l+1)%3])%p for l in range(3))
def inv(a):return pow(a%p,-1,p)
counts=collections.Counter();coords=0;markcoords=0;accepted=0;direction_checks=0
for m in range(3,15):
 for attempt in range(40):
  s=rng.sample(range(p),m);t=[rng.randrange(p) for i in range(m)];heads=[(1,s[i],t[i]) for i in range(m)]
  lines={(i,j):cross(heads[i],heads[j]) for i in range(m) for j in range(m) if i!=j}
  if any(dot(lines[i,j],heads[k])==0 for i,j,k in itertools.combinations(range(m),3)):continue
  accepted+=1
  f2={(i,j):rng.randrange(p) for i,j in lines}
  F={(i,j):tuple(f2[i,j]*v*inv(s[j]-s[i])%p for v in L) for (i,j),L in lines.items()}
  for (i,j),f in F.items():assert dot(f,heads[i])==dot(f,heads[j])==0
  i,j=rng.sample(range(m),2)
  a,b=rng.randrange(1,p),rng.randrange(1,p)
  directions=[('marked',heads[i]),('random',tuple(rng.randrange(p) for _ in range(3))),('one_secant',tuple((a*heads[i][l]+b*heads[j][l])%p for l in range(3)))]
  if m>=4:
   k,l=rng.sample([x for x in range(m) if x not in (i,j)],2);directions.append(('two_secant',cross(lines[i,j],lines[k,l])))
  for kind,x in directions:
   if x==(0,0,0):continue
   Q={ij:dot(f,x) for ij,f in F.items()}
   c=next((q for q in Q.values() if q),0)
   if not c:continue
   sec={ij:dot(L,x) for ij,L in lines.items()};D=1
   for v in sec.values():
    if v:D=D*v%p
   for (i,j),L in lines.items():
    if sec[i,j]:
     last=(s[j]-s[i])*D*inv(sec[i,j])*Q[i,j]*inv(c)%p
    else:last=D*f2[i,j]*inv(c)%p
    for l in range(3):assert L[l]*inv(s[j]-s[i])*last%p==F[i,j][l]*D*inv(c)%p
   counts[kind]+=1;coords+=3*m*(m-1)
   if kind=='marked':
    assert sum(v==0 for v in sec.values())==2*(m-1)
    for (i,j),L in lines.items():
     last=((s[j]-s[i])*Q[i,j]*inv(sec[i,j]) if sec[i,j] else f2[i,j])*inv(c)%p
     for l in range(3):assert L[l]*inv(s[j]-s[i])*last%p==F[i,j][l]*inv(c)%p
    markcoords+=3*m*(m-1)
   # test normalized zero/one/two-secant direction charts (for actual x)
   i0=next(i for i,v in enumerate(x) if v);xn=tuple(v*inv(x[i0])%p for v in x)
   assert xn[i0]==1
   Ls=[L for ij,L in lines.items() if ij[0]<ij[1] and dot(L,x)==0]
   if Ls:
    L=Ls[0];j0=next(j for j in range(3) if j!=i0 and L[j]);k0=3-i0-j0
    assert (-sum(L[z]*xn[z] for z in range(3) if z!=j0)*inv(L[j0]))%p==xn[j0]
    for M in Ls[1:]:
     v=cross(L,M)
     if v!=(0,0,0):
      k=next(z for z in range(3) if v[z]);assert x[k]
      assert tuple(a*inv(v[k])%p for a in v)==tuple(a*inv(x[k])%p for a in x)
      break
   direction_checks+=1
print('accepted heads',accepted,'counts',dict(counts),'total',sum(counts.values()),'tensor off-diagonal coordinates',coords,'marked off-diagonal coordinates',markcoords,'direction checks',direction_checks)
