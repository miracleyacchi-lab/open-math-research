from math import gcd, isqrt, prod
# Full p-1 factorizations for the few large primes used below.
F7=[3,3,5,5,5,5,7,13,31,601,390001]
F11=[3,5,5,5,5,11,13,41,71,241,521,9161,632133361]
Q7=(5**28+1)//626; Q11=(5**44+1)//626; Q31=(5**124+1)//626
cert={Q7:[2]*4+F7,(Q7+1)//2:[2]*3+F7,Q11:[2]*4+F11,(Q11+1)//2:[2]*3+F11,
23320317172851318360001:[2]*6+[3]+[5]*4+[13,17,61,313,11489,4008709],
Q31:[2]*4+[3]*2+[5]*4+[7,11,13,31,41,61,71,181,241,521,601,1741,2281,7621,9161,390001,632133361,69566521,23320317172851318360001]}
def trial(n):
 return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def prime(n,method):
 if n not in cert:return trial(n)
 fs=cert[n];assert prod(fs)==n-1 and all(prime(q,method) for q in set(fs))
 if method==1:
  # Lucas: a single generator, exact full factorization of n-1.
  return any(pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q in set(fs)) for a in range(2,1000))
 # Pocklington: separately choose a witness for each factor.
 return all(any(pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1 for a in range(2,1000)) for q in set(fs))
# (odd exponent divisor, descending path, endpoint test, endpoint prime)
rows=[(3,[390001,109,11],'mod3',3),(5,[241],'square',11),(7,[Q7,(Q7+1)//2,83],'mod3',3),(11,[Q11,(Q11+1)//2,7],'collision',13),
(13,[51169,17],'mod3',3),(17,[137],'mod3',3),(19,[457,229,23],'mod3',3),(29,[233],'mod3',3),(31,[Q31,1949],'mod3',3),(37,[3257],'mod3',3),(41,[2953,7],'collision',13),(43,[18233],'mod3',3),(47,[90617],'mod3',3),(59,[1889],'mod3',3),(61,[57097,28549,571,11],'mod3',3),(73,[1753,877,439,11],'mod3',3),(89,[2137,1069,107],'mod3',3),(103,[875089,87509],'mod3',3),(107,[857],'mod3',3),(109,[464777],'mod3',3),(131,[386713,193357],'square',11),(137,[1097],'mod3',3),(149,[1193],'mod3',3),(173,[13841],'mod3',3),(179,[1433],'mod3',3),(181,[8689,11],'mod3',3),(193,[3089],'mod3',3),(239,[1913],'mod3',3),(251,[14057],'mod3',3),(269,[2153],'mod3',3),(283,[6793,43,11],'mod3',3)]
pairs=[(233,3,29,2),(13033,7,1629,3),(35257,17,1469,2),(37993,11,1583,2),(47657,13,5957,2)]
for method in (1,2):
 for t,path,why,l in rows:
  assert prime(t,method) and len(set(path))==len(path) and all(p not in (2,5) and prime(p,method) for p in path)
  p=path[0]
  if method==1:assert pow(5,4*t,p)==p-1
  else:assert (5**(4*t)+1)%p==0
  assert all((p+1)%q==0 for p,q in zip(path,path[1:]))
  if why=='mod3':assert path[-1]%3==2
  elif why=='square':assert prime(l,method) and (path[-1]+1)%(l*l)==0
  else:assert path[-1]==7 and path[-2]!=13 and (13+1)%7==0
 used={2,5};D=1
 for p,l,d,k in pairs:
  assert p not in used and l not in used and p!=l and prime(p,method) and prime(l,method)
  assert d>1 and d%2 and gcd(d,D)==1 and (p+1)%l**k==0
  if method==1:assert pow(5,4*d,p)==p-1
  else:
   v=1
   for i in range(4*d):v=v*5%p
   assert v==p-1
  used.update([p,l]);D*=d
 assert D==654409195074999
 print('method',method,'PASS:',len(rows),'prime-divisor exclusions;',len(pairs),'disjoint pairs; D=',D)
print('All primes <=19 excluded:',[t for t,*_ in rows if t<=19])
