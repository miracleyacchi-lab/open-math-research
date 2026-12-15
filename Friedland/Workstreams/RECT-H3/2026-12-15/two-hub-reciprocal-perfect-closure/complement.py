"""Exact finite complement of n=2 integer-ratio perfect ray.
For v>=15 use paper inequalities. For 3<=v<=14 each margin is affine on j mod 10.
"""
from gates import data
def margins(v,j):
 t=v*j-3; k=v-1;Q=(3*v-1)*j-9;Y=(2*v+1)*j-6;delta=Y+2;d=v//2;b=(2*v+1)*t
 M=Q+(v-2)*(2*Q//5);Mp=Q+(v-2)*((2*Q+4)//5)
 K=b-Mp;Kp=b-M;D=Mp-M
 return (delta-6,K-(v+d//2*delta+(delta//2 if d%2 else 0)),K-(v+d//2*delta+((delta+1)//2 if d%2 else 0)),
 K-4,K-(k+3),M-1-d*delta,M-Kp-5,2*M-b-2*(k-1),M-(Kp-1+2*D))
def finite():
 out=[]
 for v in range(3,15):
  for j in range(1,11):
   p=margins(v,j);q=margins(v,j+10);slopes=tuple(y-x for x,y in zip(p,q))
   assert min(slopes)>0,(v,j,slopes)
   assert min(q)>=0,(v,j,q)
   t=v*j-3
   z=data(2,v-1,t)
   if z:
    assert all(z[-1])==(min(p)>=0)
    if min(p)<0:out.append((v,t,z[:3]))
 for v,t,shape in out:print(v,t,shape)
 print('PASS finite complement',len(out),'shapes; positive margins by j+10 in all 120 residue classes')
 return out
if __name__=='__main__':finite()
