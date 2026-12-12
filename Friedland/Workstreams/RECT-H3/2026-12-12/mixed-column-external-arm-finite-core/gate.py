# Width 2..6 allocation gate
def local(a,b,c,r,maxwidth=6):
 L=a+b-2;E=a*b-r;sig=r*L-E*c
 if E<L or sig<0:return False
 opts=[]
 for t in range(2,min(maxwidth,c,a,b)+1):
  p=(t*E+L-1)//L
  if t<=p<=min(a,b) and p*L-t*E<=sig:opts.append((t,p*L-t*E))
 dp=[0]+[10**30]*c
 for j in range(2,c+1):
  for t,s in opts:
   if j>=t:dp[j]=min(dp[j],dp[j-t]+s)
 return dp[c]<=sig
def gate(a,b,c,r,maxwidth=6):return any(local(x,y,z,r,maxwidth) for x,y,z in ((a,b,c),(a,c,b),(b,c,a)))
if __name__=='__main__':
 n=perfect=0;counts=[0]*5;pcounts=[0]*5
 for a in range(4,17):
  for b in range(a,41):
   for c in range(b+1,(a-1)*(b-1)):
    L=a+b+c-2;r=(a*b*c+L-1)//L;s=r*L-a*b*c;n+=1;perfect+=s==0
    for w in range(2,7):
     if gate(a,b,c,r,w):
      for k in range(w-2,5):counts[k]+=1;pcounts[k]+=s==0
      break
 print(n,perfect,counts,pcounts)
