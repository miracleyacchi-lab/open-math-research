from scan import gates,ceildiv

def shift_gate(b,c,r=None):
 if r is None:r=ceildiv(3*b*c,b+c+1)
 p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
 if min(k,l)<=0 or u<0 or q<0:return False,None
 s,ds=divmod(u,k);t,dt=divmod(q,l)
 S=[(s,k-ds)]+([(s+1,ds)] if ds else [])
 T=[(t,l-dt)]+([(t+1,dt)] if dt else [])
 row=[(x,sum(n*max(0,x-y) for y,n in T),3*x+2) for x,n in S if n]
 col=[(y,sum(n*max(0,x-y) for x,n in S),3*y+1) for y,n in T if n]
 return all(x<=y for _,x,y in row+col),(k,l,s,ds,t,dt,row,col)
if __name__=='__main__':
 total=both=old=new=add=perfect=pa=0;examples=[];fails=[];gaps={}
 for b in range(5,301):
  for c in range(b+1,2*b-2):
   r,p,q,u,v,H,A,B,C,D=gates(b,c)
   G=A or B or u*v<=r;F,info=shift_gate(b,c,r)
   total+=1;old+=G;new+=F;both+=F and G;add+=F and not G
   if r*(b+c+1)==3*b*c:perfect+=1;pa+=F and not G
   if F and not G and len(examples)<20:examples.append((b,c,r,info))
   if not(F or G) and len(fails)<20:fails.append((b,c,r,info))
   z=gaps.setdefault(c-b,[0,0]);z[0]+=1;z[1]+=F
 print('total old new both add perfect newperf',total,old,new,both,add,perfect,pa)
 print('examples',examples);print('fails',fails);print('gap stats',list(gaps.items())[:20])
