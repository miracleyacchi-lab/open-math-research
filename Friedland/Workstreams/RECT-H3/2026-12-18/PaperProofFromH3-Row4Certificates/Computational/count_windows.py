import numpy as np
segments=((65,273),(274,599),(65,68))
for lo,hi in segments:
 sums=[0,0,0,0]
 for a in range(13,25):
  g=[0,0,0,0]
  for b in range(lo,hi+1):
   L=a+b-2;E=np.arange(3*b+1,a*b,dtype=np.int64);R=a*b-E
   left=np.maximum(L+5,(R-1)*L//(E+1)+1)
   right=np.minimum((a-1)*(b-1)-1,R*L//E)
   nh=np.minimum(2*L-6,right)
   ul=np.maximum(2*L-5,left)
   g1=(int((nh>=left).sum()),int(np.maximum(0,nh-left+1).sum()),
       int((right>=ul).sum()),int(np.maximum(0,right-ul+1).sum()))
   for i,x in enumerate(g1):g[i]+=x
  for i,x in enumerate(g):sums[i]+=x
 print(lo,hi,'near intervals,near c,upper intervals,upper c',sums)
