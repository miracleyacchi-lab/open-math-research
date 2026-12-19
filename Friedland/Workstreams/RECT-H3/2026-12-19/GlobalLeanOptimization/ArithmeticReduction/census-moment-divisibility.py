import runpy,pathlib,sys,collections,math
F=runpy.run_path(str(next(pathlib.Path(sys.argv[1]).glob('**/fortyeight-and-hall-windows/centered.py'))))
ct=collections.Counter(); H=collections.Counter(); Dct=collections.Counter(); DH=collections.Counter()
def bnd(e,m,deg,T,t):
 if t==0:return e
 if t==1:return m
 if t>deg+1:return 0
 return min(m,T//(t-1))
for a in range(25,48):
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
   assert acc==0 and sig>=0
   Y=[x+lam for x in U]; assert all(0<=y<=tt for y,tt in zip(Y,T))
   cc=collections.Counter()
   c=L+t
   R=(a*b*c+L+c-1)//(L+c)
   overlap=(R%a==0 or R%b==0)
   mx=max(M); dm=2*mx-b
   easy=(mx<=c-2*mx and max(dm+1,0)<=b-mx and (4*mx<=c or 2*(dm+1)<=b-mx)) if (c:=L+t) else False
   for g in range(a):
    i,j=g-2,g-3
    assert max(M[i],M[j])<=e[g]
    assert T[i]-Y[i]+Y[j]>=X[g]
    deg=(max(d[i],d[j])+1<=K[g] and (M[i]+M[j]<=e[g] or d[i]+d[j]+2<=K[g]))
    if easy:assert deg
    tag='global-degree' if easy else 'local-degree' if deg else 'moment' if all(bnd(e[g],M[i],d[i],T[i]-Y[i],x)+bnd(e[g],M[j],d[j],Y[j],K[g]+1-x)<=e[g] for x in range(K[g]+2)) else 'remaining'
    cc[tag]+=1
   ct.update(cc)
   tier=next(tag for tag in ['remaining','moment','local-degree','global-degree'] if cc[tag])
   H[tier]+=1
   if overlap: Dct.update(cc); DH[tier]+=1
print('receivers',ct, sum(ct.values())); print('formats worst tier',H,sum(H.values()))

print('divisible receivers',Dct,sum(Dct.values())); print('divisible formats',DH,sum(DH.values()))
