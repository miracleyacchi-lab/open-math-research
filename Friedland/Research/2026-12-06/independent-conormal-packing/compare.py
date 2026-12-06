counts={};ex=[]
for u in range(3,31):
 for v in range(u,61):
  S=u+v-2;U=u-1;V=v-1
  for n in range(v,U*V+1):
   r=(n*u*v+n+S-1)//(n+S);t=r-n;d=u*v-r-S;k=n-t
   if not(0<t<n and 0<d<=S-2):continue
   l=(n+t-1)//t+1
   old=t>=k*((d+1)//2) and (U//2)*(V//2)>=(d+1)//2 and U*V-d>=2*((d+1)//2)
   new=l<=u and ((l==3 and 2*d<=S) or (l>=4 and (l-1)*(d+1)<=S))
   for key in ['all']+(['u>=5'] if u>=5 else []):
    c=counts.setdefault(key,[0,0,0,0]);c[0]+=1;c[1]+=old;c[2]+=new;c[3]+=new and not old
   if new and not old and u>=5 and len(ex)<10:ex.append((u,v,n,r,d,t,l))
print(counts,ex)
