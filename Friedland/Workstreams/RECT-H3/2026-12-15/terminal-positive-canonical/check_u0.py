from check import route
samples={};count=0
for t in range(21,36):
 for a in range(2*t+1,3*t):
  for b in range(max(a,t*t-4*t),t*t+4*t,3):
   L=a+b-2
   for q in range(1,t-1):
    for g in range((-(a*b+q))%t,2*q+3,t):
     if g<=0:continue
     c=(a*b+q+g)//t-L
     sig=c*g-q*L
     d=t*(t-1)-g
     if b<c<(a-1)*(b-1) and d<=L-2*t-1 and 0<=sig<L+c:
      R=t*c-q;assert R==(a*b*c+L+c-1)//(L+c)
      typ=route(a,b,c,t,g);count+=1
      Ds=q*(L-2*t+q+1)+d
      key=(g if g in (1,2,3,4) else 5,d%2,Ds%2,(c-1)%2,sig==0)
      samples.setdefault(key,(a,b,c,t,g))
for x in samples.values():route(*x,full=True)
print('u=0 targeted arithmetic',count,'full routing',len(samples))
print('complete budget examples',[(k,v) for k,v in samples.items() if k[-1]])
print('parity cases',sorted(samples))
