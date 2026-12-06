from collections import Counter
counts=Counter();examples=[];miss=[]
for u in range(3,31):
 for v in range(u,61):
  S=u+v-2;U=u-1;V=v-1
  for n in range(v,U*V+1):
   r=(n*u*v+n+S-1)//(n+S);t=r-n;d=u*v-r-S;k=n-t
   if not(0<t<n and 0<d<=S-2):continue
   l=(n+t-1)//t+1
   cross=t>=k*((d+1)//2) and (U//2)*(V//2)>=(d+1)//2 and U*V-d>=2*((d+1)//2)
   old=l<=u and ((l==3 and 2*d<=S) or (l>=4 and (l-1)*(d+1)<=S))
   new=l<=u and (l-1)*d<=S
   for key in ['all']+(['u>=5'] if u>=5 else []):
    counts[key,'total']+=1;counts[key,'cross']+=cross;counts[key,'old']+=old;counts[key,'sharp']+=new;counts[key,'new-old']+=new and not old;counts[key,'new-neither']+=new and not(old or cross);counts[key,'union']+=new or cross
    counts[key,'miss-anchor']+=l>u;counts[key,'miss-budget-only']+=l<=u and not new
   if new and not old and u>=5 and len(examples)<10:examples.append((u,v,n,r,d,t,l))
   if not new and not cross and u>=5 and len(miss)<10:miss.append((u,v,n,r,d,t,l))
print(sorted(counts.items()));print('new examples',examples);print('remaining examples (relative to these two tests only)',miss)
