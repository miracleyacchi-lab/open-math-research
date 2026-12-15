from gates import states,positive,at
from fractions import Fraction as F
from collections import Counter
import json

def direct(t,a,d,n,S):
    if not 1<=d<=t-1:return False,'d'
    u,q=divmod(n,t-1);eta=bool(q);s=t-q;m=u+eta
    if u<3:return False,'u'
    # G16(ii) mixed and G23 clean unit gate (actual z)
    for j in [1]+([s] if q else []):
        l=t-j//2;A=a-j;den=l*(l-1)
        if A<2*l or not positive(S,lambda L:L+2-a-j-2*l):return False,'geom'
        if not positive(S,lambda L:den+(l+1)*(L+2-2*j-4*l)-2-d):return False,'geom'
    # use fixed parity on two residue subprogressions. B_S B_T h, etc constant/linear.
    def check(L,v,BS,BT,mixed):
        # p upper, pad exact final; use bound rational, floors via integrality.
        if not q:p=F(0)
        else:
            l=t-s//2;P=l*(l-1)//2-1
            # p <= H_s/P+1, H_s=(Ds +/-1 or -d)/2; use upper
            p=F(q*(L-2*t+q+1)+d+1,2*P)+1
        M=v-BS-mixed-p
        if v<10 or M<=BT-1 or M<=u-1:return False
        if d>=3 and M<=u:return False # M integer >=u+1
        if d==2 and v-BS-2<2*u:return False
        if d==1 and v-BS-BT-mixed-1<u:return False
        return True
    # use exact affine bounds with slopes; parity plus mixed from exact D, v
    lo,hi,step,A,B=S
    for off in (0,1):
        start=lo+off*step
        if hi is not None and start>hi:continue
        end=None if hi is None else hi-((hi-start)%(2*step))
        sub=(start,end,2*step,A,B)
        def margins(L):
            c=at(sub,L,t);v=c-m
            D1=(t-1)*(L-t)+d
            Ds=q*(L-2*t+q+1)+d if q else 0
            odd=u*(D1%2)+(Ds%2 if eta else 0)
            mixed=int(odd%2 and d%2 and v%2)
            BS=odd//2+mixed;BT=(v-mixed+1)//2
            if q:
                l=t-s//2;P=l*(l-1)//2-1;p=F(q*(L-2*t+q+1)+d+1,2*P)+1
            else:p=0
            M=v-BS-mixed-p
            # require exact M>=u, BT using p bound (M possibly rational conservatively)
            res=[v-10,M-BT+F(999,1000),M-u+F(999,1000)]
            # Using strict > -1 rather than epsilon; 999/1000 is safe
            if d>=3:res+=[M-u-F(1,1000)]
            if d==2:res+=[v-BS-2-2*u]
            if d==1:res+=[v-BS-BT-mixed-1-u]
            return res
        for i in range(len(margins(start))):
            if not positive(sub,lambda L,i=i:margins(L)[i]):return False,'packing'
    return True,'direct'

def main():
 for t in range(6,14):
    st=Counter();fs=[];oklist=[]
    data=json.load(open(f't{t}.json'))
    for a,d,n,lo,hi,step,reason in data['failed']:
        S=states(t,a,d,n);ok,why=direct(t,a,d,n,S)
        st['ok' if ok else why]+=1
        if ok:oklist.append((a,d,n,lo,hi,step,why));st['ok_rays']+=hi is None
        else:fs.append((a,d,n,lo,hi,step,why));st['fail_rays']+=hi is None
    print(t,dict(st),'unresolved rays',Counter((d,why) for a,d,n,lo,hi,step,why in fs if hi is None),flush=True)
    json.dump({'covered':oklist,'failed':fs},open(f'direct{t}.json','w'))
if __name__=='__main__':main()
