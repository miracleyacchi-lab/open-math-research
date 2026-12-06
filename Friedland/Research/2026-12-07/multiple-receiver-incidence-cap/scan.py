from math import gcd,lcm
from collections import Counter

def cd(x,y):return -(-x//y)

def params(a,b,d):
 S=a+b-2;D=S+d;r=a*b-D;L,e=divmod(D,d);u=min(a-3,b-d-1)
 if not (4<=a<=b and 2<=d<=b-2 and 0<e<d and r>=b):return None
 q,h=divmod(d-e,e);im=min(L,(D-1)//(d+u));B=L if u>=2 else L+(e-im)//d
 return S,D,r,L,e,u,q,h,B

def old(z,b):
 S,D,r,L,e,u,q,h,B=z
 return L*u>=e and L+1+(q+bool(h))*L<=b and (not h or B>=e+h-1)

def bound(z,b,m,k=None):
 S,D,r,L,e,u,q,h,B=z;d=D-S
 if k is None:k=cd(m*d,D)
 if not (1<=m<=r and cd(m*d,D)<=k<=m):return None
 f=m-k*L
 if f<=0:return 0
 if L*u<e or L+1+q*L>b:return None
 if not h:return 0
 w=k-f*(q+1);kap=max(0,B-e+1)
 assert w*e>=f*h
 v=min(w,(b-L-1)//L-q)
 assert v>=0
 return f*max(0,h-v*kap)

def test(z,b,m,k=None):
 return bound(z,b,m,k)==0

def main():
 cnt=Counter();examples=[];perfect=[];newtriples=set();cases=[];gcd_examples=[]
 for a in range(4,51):
  for b in range(a,151):
   for d in range(2,b-1):
    z=params(a,b,d)
    if z is None:continue
    S,D,r,L,e,u,q,h,B=z
    lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
    if hi<lo:continue
    assert B==min(u*i+min(L,(D-(d+u)*i)//d) for i in range(L+1) if (d+u)*i<D)
    for c in range(lo,hi+1):
     k=r-c
     cap=bound(z,b,r,k)
     if cap is None:continue
     if cap>0:
      G=lcm(gcd(r,a),gcd(r,b),gcd(r,c))
      if cap<G:
       cnt['gcd_extra']+=1
       cnt['gcd_extra_perfect']+=int(r*S==c*D)
       if (r-k*L)*h>=G:
        cnt['gcd_extra_beyond_private_only']+=1
        if len(gcd_examples)<15:gcd_examples.append((a,b,c,r,d,L,e,u,q,h,B,k,cap,G))
      continue
     assert cd(a*b*c,S+c)==r
     cnt['new_total']+=1
     if r-k*L<=0:
      cnt['simple_groups']+=1;continue
     if old(z,b):
      cnt['prior_bilinear_nontrivial']+=1;continue
     assert h>0 and B>=e and B<e+h-1
     f=r-k*L;w=k-f*(q+1);v=cd(h,B-e+1)
     assert w*e>=f*h and v<=w
     cnt['new_nontrivial']+=1;newtriples.add((a,b,d))
     if test(z,b,r):cnt['new_nontrivial_min_budget']+=1
     if r*S==c*D:
      cnt['new_nontrivial_perfect']+=1
      perfect.append((a,b,c,r,d,L,e,u,q,h,B,v,k,f,w))
     if len(examples)<12 and a>=5:examples.append((a,b,c,r,d,L,e,u,q,h,B,v,k,f,w))
     if a>=5 and r*d<=650 and len(cases)<80:
      cases.append((r*d,a,b,c,r,d,L,e,u,q,h,B,v,k,f,w))
 for E in range(4,2004):
  a=E+2;b=2*E*E-3*E+1;d=2*E-1
  z=params(a,b,d);assert z is not None
  S,D,r,L,e,u,q,h,B=z;c=r*S//D;k=r-c;f=r-k*L;w=k-f*(q+1)
  assert (D,L,e,u,q,h,B)==(2*E*E,E,E,E-1,0,E-1,E)
  assert a<=b<=c<=(a-1)*(b-1) and cd(a*b*c,S+c)==r
  assert f>=E and w>=E-1 and not old(z,b) and test(z,b,r,k)
 cnt['new_nontrivial_triples']=len(newtriples)
 print(dict(cnt));print('examples (a,b,c,r,d,L,e,u,q,h,B,v,k,f,w):',examples)
 print('perfect examples:',perfect[:5]);print('gcd-refined examples beyond private-only cap:',gcd_examples[:5]);print('2000 unbounded-family checks passed')
if __name__=='__main__':main()
