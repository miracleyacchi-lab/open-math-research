n=0
for a in range(15,1000,2):
 for H in range(2,(a+1)//4+1):
  g=((a-2)*(a*(H+1)-1))//(4*(H+1));m=2*(H+1)*g;p=m//2;k=H*g;t=a-1;r=a*p-g;L=a+m-2;d=2*a*m-t*L-2*r;E=a-t//2;s=(d+H-1)//H;b0=m-s;r0=r-s*E
  assert r==(a*m*m+a+2*m-3)//(a+2*m-2)
  assert 2*d>L and d<=a+b0-2 and d<=(t-2)*(a+b0-2*t)
  assert min(a,b0)>=t+1 and r0>=(H+1)*t+H and 2*H<=E and H<=t//2 and s*H>=d
  n+=1
print('FAMILY arithmetic checks',n)
