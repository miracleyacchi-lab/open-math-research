import runpy,pathlib,sys,collections,math,time
F=runpy.run_path(str(next(pathlib.Path(sys.argv[1]).glob('**/fortyeight-and-hall-windows/centered.py'))))
ct=collections.Counter(); H=collections.Counter(); tail=[]; greedy=collections.Counter()
for a in range(25,48):
 F['packet'].cache_clear()
 for b in range(a,4*a):
  L=a+b-2
  u=(math.isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
  for t in range(u+1,L-5):
   E=a*b*L//(2*L+t); j=1
   while j+1<a and (j+1)*(L-j)<=E:j+=1
   if E<=j*L:continue
   M,K,d,e,X=F['graph'](a,b,t)
   T=[m*dd for m,dd in zip(M,d)]
   sig=sum(T)-sum(X); U=[]; acc=0
   for i in range(a):
    g=(i+2)%a; acc+=T[i]-X[g]-(g+1)*sig//a+g*sig//a; U.append(acc)
   lam=(min(T[i]-U[i] for i in range(a))-min(U))//2
   rec=[F['packet'](M[i],d[i],K[(i+2)%a],K[(i+3)%a],U[i]+lam) for i in range(a)]
   cc=collections.Counter()
   for g in range(a):
    i,j=g-2,g-3; cum=M[i]+M[j]-e[g]; A,B=rec[i][0],rec[j][1]
    assert max(len(A),len(B))<=e[g]
    tag='trivial' if ((max(d[i],d[j])+1<=K[g] and cum<=0) or d[i]+d[j]+2<=K[g]) else         'max' if max(A[-1],B[-1])<=K[g] and (cum<=0 or A[-1]+B[-1]<=K[g]) else         'overlap-extrema' if cum>0 and max(A[-1],B[-1],A[cum-1]+B[cum-1])<=K[g] else         'half' if cum>0 and max(A[-1],B[-1],A[cum//2-1]+B[cum-1], A[cum-1]+B[cum-cum//2-1])<=K[g] else         'rest'
    assert max(A[-1],B[-1])<=K[g]
    assert all(A[q]+B[cum-1-q]<=K[g] for q in range(max(0,cum)))
    cc[tag]+=1
    if tag=='rest':
     assert cum>0
     l=0; parts=[]
     while l<cum:
      r=l+1
      while r<cum and A[r]+B[cum-1-l]<=K[g]: r+=1
      parts.append(r)
      l=r
     greedy[len(parts)]+=1
     tail.append((a,b,L+t,g,cum,tuple(parts)))
   ct.update(cc)
   tag=next(tag for tag in ['rest','half','overlap-extrema','max','trivial'] if cc[tag])
   H[tag]+=1
print('receivers',ct, sum(ct.values())); print('formats worst tier',H,sum(H.values()))

print('greedy fallback pieces', greedy); print('fallback samples',tail)
