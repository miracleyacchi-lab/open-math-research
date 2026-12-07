import math,json

def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b): c[i+j]+=x*y
 return c

def val(a,z):
 r=0
 for x in reversed(a):r=r*z+x
 return r

def qpoly(n):
 q=[-1]*n+[0]*(n+1);q[2*n]=1
 return q

A=[-1,-1,5];n=4;labels=[3,9,17];history=[];carry_checks=0
for step in range(5):
 assert val(A,2)==2**n+1
 assert len(A)-1==n-2
 assert len(set(labels))==len(labels)
 assert all(p%2 and p%5 for p in labels)
 left=(2**n+1)*6*math.prod(p+1 for p in labels)
 right=2**(n+1)*5*math.prod(labels)
 assert left==right
 r=A+[0]*(n+1-len(A));r[0]-=1;r[n]-=1
 t=0;seq=[]
 for coeff in r:
  assert (t+coeff)%2==0
  t=(t+coeff)//2;seq.append(t);carry_checks+=1
 assert t==0 and seq[n-2]==2
 newA=mul(A,qpoly(n));newn=3*n
 rnew=newA+[0]*(newn+1-len(newA));rnew[0]-=1;rnew[newn]-=1
 low=sum(rnew[i]*2**i for i in range(n))
 assert low%2**n==0 and low//2**n==1-val(A,1)
 history.append({'source_exponent':n,'degree':len(A)-1,'next_carry':low//2**n,'labels':len(labels)})
 new=[1+2**j*(2**n-1) for j in range(1,n+1)]
 assert min(new)>max(labels)
 assert new[0]+1==2**(n+1)
 assert all(new[j]+1==2*new[j-1] for j in range(1,n))
 assert all(p%5==1 for p in new)
 labels+=new;A=newA;n=newn

for n in range(2,33):
 A=[0]+[((7*i+n)%11)-5 for i in range(1,n)]
 A[0]=2**n+1-sum(A[i]*2**i for i in range(1,n))
 B=mul(A,qpoly(n));B[0]-=1
 assert sum(B[i]*2**i for i in range(n))==2**n*(1-val(A,1))
print(json.dumps({'status':'PASS','relaxed_states':history,'all_carry_integrality_checks':carry_checks,'generic_polynomial_identity_controls':31},indent=2))
