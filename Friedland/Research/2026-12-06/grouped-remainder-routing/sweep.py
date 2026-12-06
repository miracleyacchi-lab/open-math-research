from audit import check
import numpy as np

def main():
 rng=np.random.default_rng(6120620)
 cases=[]
 for a in range(3,10):
  for b in range(a,13):
   for n in range(b,min(26,(a-1)*(b-1))+1):
    if a==3 and b==n and b%2:continue
    s=a+b+n-2;r=(a*b*n+s-1)//s;q,t=divmod(r,n);d=(a-q)*(b-q)-q*(n+q-2)-t
    if d>0:cases.append((n,a,b,q,t,r*s==a*b*n))
 for p in (1009,1013):
  cnt=full=perfect=pfull=line=lfull=0;failed=[];basefail=localfail=0
  for n,u,v,q,t,isperfect in cases:
   d,base,R,single,R0,local=check(n,u,v,q,t,p,rng);cnt+=1;full+=R==base;perfect+=isperfect;pfull+=isperfect and R==base;line+=d==1;lfull+=d==1 and R==base
   basefail+=base!=n*d;localfail+=R0!=t*(d-local)
   if R<base:failed.append((n,u,v,q,t,d,base-R,single))
  print('SWEEP',p,'cases',cnt,'full',full,'perfect',perfect,'perfect_full',pfull,'line',line,'line_full',lfull,'baseline_sample_deficit',basefail,'onehot_sample_deficit',localfail,'failures',failed,flush=True)
if __name__=='__main__':main()
