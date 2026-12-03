from bounds import *
import json
from pathlib import Path
ROOT=Path(__file__).parent

def scan():
    count=eligible=im=basic_im=conditional_old=conditional_new=none=0
    cases=[];best=[]
    for a in range(4,36):
      for b in range(a,46):
        for c in range(b,min((a-1)*(b-1)-1,90)+1):
          d=(a,b,c); N=a*b*c;D=sum(d)-2;r=ceildiv(N,D);slack=N-(r-1)*D
          count+=1
          v=bound(d,r)
          if v is None:none+=1;continue
          old,new,info=v
          if info[1]>0:
            eligible+=1
            bb=compatible(d,r,False)
            hh=hbound(tuple(x-1 for x in d),bb[0]);assert hh is not None
            basic_im+=max(old,hh+1)>old
          conditional_old+=slack<=old; conditional_new+=slack<=new
          if new>old:
            im+=1
            if old<slack<=new:cases.append((N,a,b,c,r,slack,old,new,*info[:4]))
            if len(best)<20 or new-old>min(x[0] for x in best):
                best.append((new-old,a,b,c,r,old,new));best=sorted(best,reverse=True)[:20]
      if a%5==0:print('PROGRESS',a,count,im,len(cases),flush=True)
    cases.sort();stats=dict(formats=count,excluded_prior_or_new_rank_budget=none,multimark_eligible=eligible,basic_improved=basic_im,refined_improved=im,old_conditional_candidates=conditional_old,new_conditional_candidates=conditional_new,additional_candidates=len(cases))
    print('SCAN',stats,flush=True)
    for x in cases[:20]:print('CANDIDATE',x,flush=True)
    for x in best:print('MAX_IMPROVEMENT',x,flush=True)
    (ROOT/'scan.json').write_text(json.dumps(dict(stats=stats,candidates=cases,best=best),indent=2))
if __name__=='__main__':scan()
