from fractions import Fraction as Q
from math import isqrt, prod
M=8000000
s=bytearray(b'\1')*(M+1);s[:2]=b'\0\0'
for p in range(2,isqrt(M)+1):
 if s[p]:s[p*p::p]=b'\0'*((M-p*p)//p+1)
allowed={}
for k in range(2,80,2):
 n=k
 for p in (2,5):
  while n%p==0:n//=p
 factors=[p for p in range(3,n+1) if s[p] and n%p==0]
 if all(p%3==1 for p in factors) and prod(factors)==n:allowed[k]=set(factors)
labels=[];w=Q(0)
for n in range(2,65537,2):
 if n%3!=2 or n%5:continue
 m=n
 for p in (2,5):
  while m%p==0:m//=p
 if m!=1:continue
 w+=Q(2,n)
 if s[n-1]:labels.append(n-1)
assert labels==[19,79,199,499,1249,1279,1999,4999,5119,12799,20479,31249,49999,51199]
roots={7,31,127,*[p for p in labels if p>79]}
next11=[k*11-1 for k,fs in allowed.items() if k%6==4 and 11 not in fs and s[k*11-1]]
levels=[set() for _ in range(6)];levels[5]=roots;levels[4].update(next11)
children={}
for d in range(5,0,-1):
 for z in levels[d]:
  if z>=100000:continue
  cc=[k*z-1 for k,fs in allowed.items() if k%6==2 and z not in fs and s[k*z-1]]
  children[d,z]=cc;levels[d-1].update(cc)
values={}
for d in range(6):
 for z in levels[d]:
  if d==0 or z>=100000:values[d,z]=Q(z+1,z-1);continue
  values[d,z]=Q(z+1,z)*max([Q(80*z,80*z-2)]+[values[d-1,y] for y in children[d,z]])
C=max(Q(4,3),Q(4,3)*Q(24,22),Q(4,3)*Q(12,11)*max([Q(880,878)]+[values[4,y] for y in next11]))
U=Q(7,36)-w
V=C*prod(values[5,z] for z in roots)*Q(3072,3071)/(1-U)
assert C==Q(358400,240189) and U==Q(42293,288000000)
assert V==Q(18947833389984391651198529634912174080000000000000000000000000000000000000000000000,9476230105377832188453394727660312953366398272507535065103957028696183570208485899)
assert V*(1+Q(1,4096))*(1+Q(1,5**11))<2
assert V*(1+Q(1,8192))*(1+Q(1,5**6))<2
def coarse(z,d=3):
 if not d:return Q(z+1,z-1)
 opts=[Q(14*z,14*z-2)]
 for k in (2,8):
  if s[k*z-1]:opts.append(coarse(k*z-1,d-1))
 return Q(z+1,z)*max(opts)
C3=Q(4,3)*max(Q(1),Q(24,22),Q(12,11)*max(coarse(43),Q(110,108)))
assert C3==Q(112,75)
cs=[C3*coarse(7)*coarse(31)*coarse(127)*Q(3072,3071),Q(16,9)*Q(16,15)*Q(128,126)*Q(3072,3071),Q(4,3)*Q(16,15)*Q(128,126)*Q(3072,3071)]
assert max(cs)<Q(99,50) and 1-Q(99,100)*Q(1025,1024)*Q(1001,1000)>Q(1,125)
print('C',C,'U',U,'V',V,'caps',cs,'PASS independent sieve/layers')
