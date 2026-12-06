from scan import *
@lru_cache(maxsize=15000)
def local_grid(F,W,h,e,V,B,A,L,b,tile=8,prior_full=False):
 U={}
 for i in range(F+1):
  for j in range(W+1):
   lo=max(0,i*h-j*e)
   if not i or not j or not h or (not prior_full and A*i+L*j<=b):
    U[i,j]=lo;continue
   lim=min(i*h,U[i-1,j]+h,U[i,j-1],U[i-1,j]+U[i,j-1]-max(0,(i-1)*h-(j-1)*e))
   if not prior_full:
    for a in range(1,min(i,tile)+1):
     for c in range(1,min(j,tile)+1):
      if a==i and c==j:continue
      lim=min(lim,U[a,c]+U[i-a,j-c])
   U[i,j]=cap(i,j,h,e,V,B,[(1,U[i-1,j])],[(1,U[i,j-1])],lim)
 return U[F,W]

# Local max-rank tile, repeated with common radial data. Leftover uses previous cap.
@lru_cache(maxsize=200000)
def pack(F,W,h,e,V,B,A,L,b):
 base=old_prefix(F,W,h,e,V,B)
 if base==max(0,F*h-W*e):return base,None
 best=base;wit=None
 # Full local tile is exact, with label capacity A*x+L*y <= b.
 # Search repeated tile + one residual; this is a sufficient menu, not an optimum.
 for x in range(1,min(F,(b-L)//A)+1):
  for y in range(1,min(W,(b-A*x)//L)+1):
   q=min(F//x,W//y)
   if not q:continue
   a=F-q*x;c=W-q*y
   v=q*max(0,x*h-y*e)+old_prefix(a,c,h,e,V,B)
   if v<best:best=v;wit=(x,y,q,a,c)
   if best==max(0,F*h-W*e):return best,wit
 return best,wit

def run(a_max=14,b_max=38,count=32):
 cnt=Counter();extras=[];grid_extras=[];local_improvement=[]
 for a in range(4,a_max+1):
  for b in range(a,b_max+1):
   for d in range(2,b-1):
    z=params(a,b,d)
    if z is None:continue
    S,D,r,L,e,u,qmax,B=z
    if L*u<e:continue
    lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
    for c in range(lo,hi+1):
     k=r-c;F=r-k*L
     if F<=0:continue
     G=lcm(gcd(r,a),gcd(r,b),gcd(r,c));opts=[(Q,d-e-Q*e,k-F*(Q+1),(b-L-1)//L-Q,(Q+1)*L+1) for Q in range(qmax+1)]
     if F>count or not any(W<=count for _,h,W,V,A in opts):continue
     cnt['eligible']+=1
     old=min(old_prefix(F,W,h,e,V,B[:h]) for Q,h,W,V,A in opts)
     if old<G:cnt['old_zero']+=1;continue
     prev=old
     for Q,h,W,V,A in opts:
      if W>count:continue
      x=grid(F,W,h,e,V,B[:h],0,0,False)[F,W]
      prev=min(prev,x)
      if prev<G:break
     if prev<G:cnt['full_prefix_extra']+=1;continue
     best=prev;bestpack=old;choice=None;wp=None
     for Q,h,W,V,A in opts:
      if W>count:continue
      x=local_grid(F,W,h,e,V,B[:h],A,L,b)
      y,pw=pack(F,W,h,e,V,B[:h],A,L,b)
      if y<bestpack:bestpack=y;wp=(Q,h,F,W,V,A,pw)
      if min(x,y)<best:best=min(x,y);choice=(Q,h,F,W,V,A,x,y,pw)
     cnt['new_strict']+=best<prev
     if best<G:
      cnt['new_extra']+=1;cnt['new_direct']+=best==0;cnt['new_perfect']+=r*S==c*D
      if bestpack<G:cnt['pack_only_covers']+=1
      if len(extras)<30:extras.append((a,b,c,r,d,G,old,prev,best,choice))
     elif best<prev and len(local_improvement)<15:local_improvement.append((a,b,c,r,d,G,old,prev,best,choice))
  print('a',a,dict(cnt),flush=True)
 print('FINAL',dict(cnt));print('EXTRAS',extras);print('IMPROVED',local_improvement)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
