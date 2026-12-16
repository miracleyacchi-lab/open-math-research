from random import Random
P=65537
def source(a,q,n,seed):
 H=q-a-11;R=q-5
 assert H>=5 and n>=H+9 and n<=q-12
 E=sorted(set(range(H+3,R-3))-{H+4,H+6,R-5,R-7})
 assert len(E)==a-4 and all(u in E for u in range(n-4,n+2))
 K=sorted(set(range(q))-set(E)-{1,q-1})
 D=sorted(set(E)|{1,q-1});c1,c2=2,q-2
 z=lambda k : k-q if k>n else k
 assert all(abs(z(k))<=15 for k in K)
 rng=Random(307*a+851*q+n*79+seed)
 X=[[1<<rng.randrange(4)for e in E]for i in range(2)]
 V=[[1<<rng.randrange(4)for _ in range(q)]for i in range(2)]
 Z=[[1<<rng.randrange(4)for _ in range(q)]for i in range(2)]
 for i in range(2):
  for e in range(n-4,n+2): X[i][E.index(e)]=1 if n-2<=e<n else 1+i
  for h in [H,R]:
   for m in range(h-1,h+2):V[i][m]=1
  for m in range(n-2,n+2):V[i][m]=1
  for k in [2,q-2]:Z[i][k]=1
  for k in [0,4]:Z[i][k]=1 if i==0 else 4
 def free(e,k):
  if k in [H,R]:return False
  u=e+z(k)
  if (e<n)!=(u<n) and k not in (c1,c2):return False
  if not (H<u<R-1):return False
  return True
 M=[(u,k) for u in E for k in K if free(u,k) and k not in (c1,c2)]
 rng.shuffle(M)
 must=[(u,k) for u in E for k in (c1,c2)]
 assert all(free(*w) for w in must)
 return dict(a=a,q=q,n=n,H=H,E=E,K=K,D=D,c1=c1,c2=c2,X=X,V=V,Z=Z,must=must,opts=M)

def system(data,fixed=None,debug=False):
 a,q,n,H,E,K,D,c1,c2,X,V,Z,must,M=(data[i] for i in ('a','q','n','H','E','K','D','c1','c2','X','V','Z','must','opts'))
 N=4*(a-2)+4
 B=N-2
 def val(i,h,k):return Z[i][k]*V[i][(h+k)%q]
 C={}
 for i in (0,1):
  for b in (0,1):
   C[i,b]=[(64//val(i,b-i,k))*val(1-i,b-i,k) for k in K]
 extra=[(u,v) for s in [H,q-5] for u,v in [(s,s),(s,s-1),(s+1,s)]]
 def col(e,k):
  g=[X[i][E.index(e)]*val(i,e,k) for i in (0,1)]
  def row(i,b,h):
   return g[i]*int((h-k)%q<e+i and (h!=k or b))
  def vertical(c,u):
   if u in E:return int(e==u and k==c)
   if u==1:return row(0,1,c)
   if u==q-1:return row(1,0,c)
   if u==0:return row(1,1,c) if c==c1 else row(0,0,c)
   raise ValueError((c,u))
  def response(h,b):
   if h in K:
    if h==(c1,c2)[b]:return vertical(h,0)
    return row(b,b,h)
   return vertical((c2,c1)[b],h)
  Y=[]
  for i in (0,1):
   Y.extend(g[i]*int(e==v) for v in E)
   Y.extend(row(i,1,h) for h in D)
   Y.extend(sum(y*row(i,b,h) for y,h in zip(C[i,b],K)) for b in (0,1))
  Y.extend([row(0,0,c1),row(1,1,c2)])
  assert len(Y)==B
  for h in range(q):Y.extend([response(h,0),response((h-2)%q,1)])
  for u,v in extra:Y.extend([response(u,0),response(v,1)])
  return Y
 ranks={};piv=[];pool=[];Y=B+2*q+2*len(extra)
 for e,k in (must+M if fixed is None else fixed):
  v=col(e,k)+[0]*B
  if len(piv)<B:v[Y+len(piv)]=1
  for d,t in ranks.items():
   if v[d]:
    m=v[d];v=[(x-m*y)%P for x,y in zip(v,t)]
  d=next((d for d in range(B) if v[d]),None)
  if d is not None:
   m=pow(v[d],-1,P);ranks[d]=[v0*m%P for v0 in v]
   piv.append((e,k))
   continue
  if (e,k) in must and fixed is None:
   if debug:print('mand dep',e,k)
   return None
  if len(piv)==B:
   pool.append(((e,k),v[B:Y],v[Y:]))
 if len(piv)!=B:
  if debug:print('maxrank',len(piv),B,len(must),len(M))
  return None
 def score(d,f):return [(i//2)for i in range(0,len(d),2) if (d[i]*f[i+1]-f[i]*d[i+1])%P==0]
 good=None
 for idx,(w,g,_) in enumerate(pool):
  for y,k,_ in pool[idx+1:]:
   miss=score(g,k)
   if not miss:
    return piv+[w,y]
   if good is None or len(miss)<len(good):good=miss
 if debug:print('rank',len(piv),'resid',len(pool),'best',good)
 return None

if __name__=='__main__':
 for q in [41,42,44,45,46]:
  for i in range(5):
   d=source(25,q,19,i)
   f=system(d,debug=True)
   if f:
    print('success',q,i,len(f));break

