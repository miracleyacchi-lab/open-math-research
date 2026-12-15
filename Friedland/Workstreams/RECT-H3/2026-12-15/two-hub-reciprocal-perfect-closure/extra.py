"""Additional g=5 divisibility branch for a=5, perfect budget r/c=1/v."""
from math import gcd
def data5(v,j):
 assert gcd(2*v+1,5)==5
 tau=v*j-15; b=(2*v+1)*tau//5;c=(3*v-1)*tau//5-3;L=b+3
 if not(5<=b<c<4*(b-1) and c>L):return
 Q=c//v;Y=L//v;delta=Y+2;d=v//2;R=(2*v+1)*Q;E=5*b-R
 assert Q*v==c and Y*v==L and E==2*L+Y and R*L==E*c
 M=Q+(v-2)*(2*Q//5);Mp=Q+(v-2)*((2*Q+4)//5);K=b-Mp;Kp=b-M;D=Mp-M
 return 5,b,c,R,E,Y,d,delta,M,Mp,K,Kp

def margins(v,j):
 tau=v*j-15; b=(2*v+1)*tau//5;Q=(3*v-1)*j//5-9;Y=(2*v+1)*j//5-6;delta=Y+2;d=v//2
 M=Q+(v-2)*(2*Q//5);Mp=Q+(v-2)*((2*Q+4)//5);K=b-Mp;Kp=b-M;D=Mp-M
 return (delta-6,K-(v+d//2*delta+(delta//2 if d%2 else 0)),K-(v+d//2*delta+((delta+1)//2 if d%2 else 0)),
 K-4,K-(v+2),M-1-d*delta,M-Kp-5,2*M-b-2*(v-2),M-(Kp-1+2*D))
def finite():
 out=[]
 for v in range(7,67,5):
  for j in range(1,11):
   p=margins(v,j);q=margins(v,j+10)
   assert min(y-x for x,y in zip(p,q))>0 and min(q)>=0
   z=data5(v,j)
   if z and min(p)<0:out.append((v,j,z))
 return out
if __name__=='__main__':
 out=finite()
 for v,j,z in out:print('v,j',v,j,'shape',z[:3],'normalized block',v*z[4], 'G54 ray' if (v*j-15)%5==0 else 'extra')
 print('PASS extra g=5 complement',len(out),'shapes; 120 affine residue classes')
