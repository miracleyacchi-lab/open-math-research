from math import gcd,lcm

def cd(x,y):return -(-x//y)
def expected(d,m):return cd((d+1)*m*m,m+d)
def previous(d):return 2*d*d+d-(4 if d%2==0 else 2)
def parameters(d,m):
 s=d+1;r=expected(d,m);h=m-r//s;K=r%s;W=m-h;e=d-h
 return s,r,h,K,W,e

def plan(d,m):
 s,r,h,K,W,e=parameters(d,m)
 if not (1<=h<=d and K<=h*h and W>=2):return None
 Q=h*h-K;c=min(d,2*(e+min(K,h)));g=c-2*e;A=Q-e*W
 if A<=0:return (h,K,W,e,Q,c,0,[(W,None)])
 if K==0 or g<=0:return None
 b=max(2,cd(A,g));rem=W-2*s*b
 if rem<0:return None
 blocks=[(b,(i,j)) for i in range(s) for j in range(2)]
 if rem==1:
  if g*b-A<e:return None
  blocks[0]=(b+1,(0,0))
 elif rem>=2:blocks.append((rem,None))
 assert sum(B for B,_ in blocks)==W
 for i in range(min(s,2)):
  bs=[B for B,x in blocks if x is not None and x[0]==i]
  assert len(bs)==2 and all(e*(W-sum(bs))+c*B>=Q for B in bs)
 return (h,K,W,e,Q,c,b,blocks)

if __name__=='__main__':
 counts=dict(all=0,full=0,pure=0,nonpure=0,highK=0,nonpure_highK=0)
 examples=[]
 for d in range(4,81):
  for m in range(2*(d+1),previous(d)):
   counts['all']+=1;z=plan(d,m)
   if z is None:continue
   h,K,W,e,Q,c,b,blocks=z;counts['full']+=1;counts['pure' if b==0 else 'nonpure']+=1
   oldK=cd((d+1)*d*d,m+d)
   if oldK>d:counts['highK']+=1;counts['nonpure_highK']+=b>0
   if b>0 and oldK>d and len(examples)<14:examples.append((2*d+2,m,h,K,b,e,oldK))
 print('d4..80 below prior sufficient continuous tail',counts)
 print('first nonpure examples beyond K_old>d',examples)
 for t in range(1,1001):
  d=6*t+2;m=30*t+22;z=plan(d,m)
  assert z is not None and z[0]==5*t+2 and z[1]==1 and z[2]==25*t+20 and z[3]==t and z[6]==2
  assert expected(d,m)==(6*t+3)*(25*t+20)+1
  assert cd((d+1)*d*d,m+d)>d
 print('1000 infinite-family arithmetic checks PASS')
