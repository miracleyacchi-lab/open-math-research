count=0
for t in range(128,256):
 for s in (1,2,t//2,t-2,t-1):
  l=t-s//2;j=t-s
  for z in (0,1,10,1000):
   A=2*l;B=A+z;ordinary=j*(A+B-1-j)
   for w in (1,3,5,t-1 if t%2==0 else t-2):
    for r in range(2,A+1):
     delta=max(2*l-r,0)**2//4
     assert (((A-r)*(B-r)-max(0,w+2-r))*l*(l-1)) >= ordinary*delta
     count+=1
print('G16 mixed scalar inequality checks',count)
