from scan import *
@lru_cache(maxsize=10000)
def C(F,W,h,e,V,B,stage):
 # 0: full old grid, 1: multiple deletion, 2: small tile packing, 3: integer chord + forward pass.
 return grid(F,W,h,e,V,B,6 if stage>=2 else 0,1 if stage>=3 else 0,stage>=1)[F,W]

def run(a_max=12,b_max=30,max_count=24):
 cnt=Counter();ex=[];ex_extra=[];examples_by_stage={i:[] for i in range(4)}
 for a in range(4,a_max+1):
  for b in range(a,b_max+1):
   for d in range(2,b-1):
    z=params(a,b,d)
    if z is None:continue
    S,D,r,L,e,u,qmax,B=z
    lo=max(b,(r-1)*S//(D+1)+1);hi=min((a-1)*(b-1),r*S//D)
    for c in range(lo,hi+1):
     k=r-c;F=r-k*L
     if F<=0:continue
     G=lcm(gcd(r,a),gcd(r,b),gcd(r,c));opts=[(Q,d-e-Q*e,k-F*(Q+1),(b-L-1)//L-Q) for Q in range(qmax+1)]
     if F>max_count or not any(W<=max_count for _,h,W,V in opts):continue
     cnt['eligible']+=1
     old=min(old_prefix(F,W,h,e,V,B[:h]) for _,h,W,V in opts)
     if old<G:cnt['old_depth3_zero']+=1;continue
     prev=old
     for stage in range(4):
      cur=prev;choice=None
      for Q,h,W,V in opts:
       if W>max_count:continue
       x=C(F,W,h,e,V,B[:h],stage)
       if x<cur:cur=x;choice=(Q,h,F,W,V)
       if cur<G:break
      cnt[f'stage{stage}_strict']+=cur<prev
      if cur<G:
       cnt[f'stage{stage}_extra']+=1;cnt[f'stage{stage}_direct']+=cur==0;cnt[f'stage{stage}_perfect']+=r*S==c*D
       row=(a,b,c,r,d,G,old,prev,cur,choice)
       if len(examples_by_stage[stage])<25:examples_by_stage[stage].append(row)
       if stage>=1:ex_extra.append(row)
       break
      prev=cur
  print('a',a,dict(cnt),flush=True)
 print('FINAL',dict(cnt));print('BY_STAGE',examples_by_stage);print('NEW_ONLY',ex_extra[:60])
if __name__=='__main__':run(*map(int,sys.argv[1:]))
