from collections import Counter

def params(b,c):
 r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
 return r,p,q,u,v,k,l

def gates(b,c):
 r,p,q,u,v,k,l=params(b,c)
 if k<=0 or l<=0:return False,False,False
 s,ds=divmod(u,k);t,dt=divmod(q,l)
 S=[(s,k-ds)]+([(s+1,ds)] if ds else [])
 T=[(t,l-dt)]+([(t+1,dt)] if dt else [])
 row=all(sum(n*max(0,x-y) for y,n in T)<=3*x+2 for x,m in S if m)
 col=all(sum(m*max(0,x-y) for x,m in S)<=3*y+1 for y,n in T if n)
 return row and col,col,row

if __name__=='__main__':
 counts=Counter(); ex=[];perf=[]
 for b in range(5,301):
  for c in range(b+1,2*b-2):
   a,x,y=gates(b,c);r,*_=params(b,c);counts.update(total=1,old=a,one=x,row=y,add=x and not a)
   if x and not a:
    if len(ex)<30:ex.append((b,c,params(b,c)))
    if r*(b+c+1)==3*b*c:perf.append((b,c,params(b,c)))
 print(counts);print('new examples',ex);print('perfect additions',len(perf),perf[:30]);
 for s in range(3,30,2):
  b0=200*s*s;res=[]
  for b in range(b0,b0+2*s*3):
   if (b+(s-1)//2)%2==0:res.append(gates(b,b+s))
  print(s,Counter(res))

def global_gate(b,c):
 r,p,q,u,v,k,l=params(b,c)
 if k<=0 or l<=0:return False
 s,ds=divmod(u,k);t,dt=divmod(q,l)
 S=[(s,k-ds)]+([(s+1,ds)] if ds else [])
 T=[(t,l-dt)]+([(t+1,dt)] if dt else [])
 K=sum(m*n*max(0,x-y) for x,m in S for y,n in T)
 return K<=r and s+bool(ds)<=4*t+1
