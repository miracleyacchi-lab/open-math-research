import random,math,time,sys,json,itertools
from collections import Counter

def el(v,B,add=True):
 while v:
  b=v.bit_length()-1
  z=B[b]
  if not z:
   if add:B[b]=v
   break
  v^=z
 return v

def basis(A,n):
 B=[0]*n
 for v in A:el(v,B)
 return B

def null(B):
 free=[]
 for i,r in enumerate(B):
  if not r:free.append(i)
 C=[0]*len(free)
 for k,i in enumerate(free):
  x=1<<i
  for j in range(i+1,len(B)):
   if (B[j]&x).bit_count()&1:x|=1<<j
  C[k]=x
 return C

def graph(a,b,u):
 for _ in range(30):
  X=[i%a for i in range(u)]
  Y=[j%b for j in range(u)]
  random.shuffle(Y)
  for j in range(300):
   seen=set()
   for i,p in enumerate(zip(X,Y)):
    if p in seen:
     k=random.randrange(u);Y[i],Y[k]=Y[k],Y[i];break
    seen.add(p)
   else:break
  if len(set(zip(X,Y)))==u:return sorted(zip(X,Y))
 raise ValueError

def widths(a,b,c):
 l=a+b-2;r=(a*b*c+c+l-1)//(l+c);E=a*b-r;d=E-l
 return [(k,(k*r+r-c-1)//(r-c))for k in range(1,101)if (k*r+r-c-1)//(r-c)*d<=k*E and (k*r+r-c-1)//(r-c)<=r]
def support(a,b,c,seed,iters=12,tries=1200,wd=0,verbose=True):
 random.seed(seed)
 l=a+b-2;r=(a*b*c+c+l-1)//(l+c);E=a*b-r;d=E-l;k,t=widths(a,b,c)[wd]
 n=E+t;start=time.time()
 print((a,b,c,r,E,d,k,t,n),flush=True)
 fail=Counter()
 for it in range(iters):
  U=graph(a,b,n)
  xx=[sum(1<<v for v,(x,y) in enumerate(U) if x==i) for i in range(a)]
  yy=[sum(1<<v for v,(x,y) in enumerate(U) if y==i) for i in range(b)]
  base=[];pairs=[];arms=[];B=[0]*n
  for tt in range(t):
   for _ in range(tries):
    p=random.uniform(.60,.86)
    X=sum(1<<i for i in range(a) if random.random()<p)
    Y=sum(1<<j for j in range(b) if random.random()<p)
    xi=sum(z for i,z in enumerate(xx)if X>>i&1)
    yi=sum(z for j,z in enumerate(yy)if Y>>j&1)
    v=xi&yi
    if not el(v,B,False):continue
    A=[z&yi for z in xx]+[z&xi for z in yy]
    if 0 in A:continue
    test=B[:]
    if sum(bool(el(z,test))for z in A)<l+1:continue
    el(v,B);base.append(v);pairs.append([X,Y]);arms.append(A);break
   else:break
  if len(base)<t:fail['early',len(base)]+=1;continue
  V=[null(basis(base+A,n))for A in arms]
  z=sum(map(len,V))-d*t
  if verbose:print('it',it,'excess',z,'sec',round(time.time()-start,2),flush=True)
  if z>k*E-d*t:fail['basis',z]+=1;continue
  # only ambient coordinates off the base pivots
  free=[i for i,r0 in enumerate(B) if not r0]
  V=[[sum(((x>>i)&1)<<j for j,i in enumerate(free))for x in C]for C in V]
  for attempt in range(50):
   T=[0]*(E*k);G=[]
   for h,P in enumerate(V):
    J=[j for j in range(k) if t*j//k<=h]
    gs=list(range(1,2**len(J))) if len(J)<=6 else random.sample(range(1,2**len(J)),40)
    random.shuffle(gs)
    if len(J)>1 and h<t*(len(J)+0)//k and h>(len(J)-1)*E//d-3:gs.sort(key=lambda g:-(g>>(len(J)-1)))
    for g in gs:
     W=T[:]
     tpl=sum(1<<(j*E) for j in J if g>>j&1)
     if all(el(w*tpl,W) for w in P):
      G.append(g);T=W;break
    else:break
   if len(G)==t:
    print('FOUND',a,b,c,t,k,attempt,'time',time.time()-start,flush=True)
    obj=dict(a=a,b=b,c=c,r=r,k=k,t=t,d=d,E=E,n=n,U=U,P=pairs,G=G,free=free)
    json.dump(obj,open(f'rec/gale{a}_{b}_{c}.json','w'))
    return obj
   fail['G',len(G)]+=1
 print(fail.most_common(10),time.time()-start,flush=True)
if __name__=='__main__':
 for a,b,c in [(37,37,1130),(37,38,1163),(37,44,1366),(37,46,1433)]:
  support(a,b,c,100,iters=12)
