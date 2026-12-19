import runpy,pathlib,sys,collections,math
F=runpy.run_path(str(next(pathlib.Path(sys.argv[1]).glob('**/fortyeight-and-hall-windows/centered.py'))))
ct=collections.Counter(); H=collections.Counter(); query_keys=set(); degree_bounds=collections.Counter(); raw_cases=0; queries=0
def bnd(e,m,d,T,t):
 if t==0:return e
 if t==1:return m
 if t>d+1:return 0
 return min(m,T//(t-1))
for a in range(25,48):
 F['packet'].cache_clear()
 for b in range(a,4*a):
  L=a+b-2
  u=(math.isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
  for t in range(u+1,L-5):
   E=a*b*L//(2*L+t); j=1
   while j+1<a and (j+1)*(L-j)<=E:j+=1
   if E<=j*L:continue
   c=L+t; M,K,d,e,X=F['graph'](a,b,t)
   T=[m*dd for m,dd in zip(M,d)]
   sig=sum(T)-sum(X); U=[];acc=0
   for i in range(a):
    g=(i+2)%a; acc+=T[i]-X[g]-(g+1)*sig//a+g*sig//a; U.append(acc)
   lam=(min(T[i]-U[i] for i in range(a))-min(U))//2
   Y=[u+lam for u in U]
   R=(a*b*c+L+c-1)//(L+c)
   if R%a==0 or R%b==0:continue
   rec=[F['packet'](M[i],d[i],K[(i+2)%a],K[(i+3)%a],Y[i]) for i in range(a)]
   for g in range(a):
    i,j=(g-2)%a,(g-3)%a; cum=M[i]+M[j]-e[g]
    if max(d[i],d[j])+1<=K[g] and (cum<=0 or d[i]+d[j]+2<=K[g]):continue
    if all(bnd(e[g],M[i],d[i],T[i]-Y[i],x)+bnd(e[g],M[j],d[j],Y[j],K[g]+1-x)<=e[g] for x in range(K[g]+2)): continue
    raw_cases+=1
    A,B=rec[i][0],rec[j][1]
    bound=[]
    if cum<=0 or A[-1]+B[-1]<=K[g]:
     tag='max'
     bound=[(i,0,A[-1]),(j,1,B[-1])]
    else:
     if A[cum-1]+B[cum-1]<=K[g]:
      tag='one'; bound=[(i,0,A[cum-1]),(j,1,B[cum-1])]
     else:
      r=1
      while r<cum and A[r]+B[cum-1]<=K[g]:r+=1
      assert r<cum and A[-1]<=K[g] and B[-1]<=K[g]
      assert A[cum-1]+B[cum-r-1]<=K[g]
      tag='two'; bound=[(i,0,A[r-1]),(i,0,A[cum-1]),(j,1,B[cum-r-1]),(j,1,B[cum-1])]
     bound += [(i,0,K[g]),(j,1,K[g])]
    ct[tag]+=1
    for owner,side,v in set(bound):
     if d[owner]+1<=v:
      degree_bounds[tag]+=1; continue
     _,_,q,mask=rec[owner]
     query_keys.add((M[owner],d[owner],q,mask,side,v+1))
     queries+=1
print('raw rows after degree, moment and divisibility',raw_cases,ct)
print('queries with repetitions',queries,'unique',len(query_keys),'degree eliminated',degree_bounds)
