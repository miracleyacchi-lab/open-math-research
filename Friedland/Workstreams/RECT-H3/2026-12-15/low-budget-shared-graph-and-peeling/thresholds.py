from fractions import Fraction as F
from math import ceil
from gates import states,at
from check import loss
import json
out=[]
for row in json.load(open('ray_witnesses.json')):
    t,a,d,n,lo,hi,step,A0,B0,ans,cap,gap=row
    w,h,J,K,KA,KB=ans
    u,q=divmod(n,t-1);s=t-q;m=u+bool(q)
    def margins(L):
        c=at((lo,None,step,A0,B0),L,t);v=c-m;b=L+2-a
        z=[v-300,b-t-(3*t+1)]
        if q:
            # 100 groups of each type reserved, plus one for parity
            z += [(F(v,2)-101)*(sum(KA)+sum(KB))-(F(q*L,2)+10) if w else (v-100)*sum(KB)-(F(q*L,2)+10)]
            A=a-s;B=b-s
            Ds=q*(L-2*t+q+1)+d
            for r in range(2,A):
                gamma=max(loss(KA,r),loss(KB,r))
                z += [(A-r)*(B-r) - gamma*(Ds+1)-11]
        if u:
            A=a-1;B=b-1;den=t*(t-1);D1=(t-1)*(L-t)+d
            for r in range(2,2*t):
                delta=(2*t-r)**2//4
                z += [((A-r)*(B-r)-1)*den-(D1+2*den)*delta]
        return z
    x=margins(lo);y=margins(lo+step)
    k=0
    for f,g in zip(x,y):
        assert g>=f
        if f<0:
            assert g>f
            k=max(k,ceil(-F(f,g-f)))
    start=lo+k*step
    assert all(v>=0 for v in margins(start))
    out.append((t,a,d,n,lo,start,step,k))
for t in (3,4,5):
    rows=[x for x in out if x[0]==t]
    print(t,'max ray start',max(x[5] for x in rows),'total untreated ray prefix triples before existing theorems',sum(x[-1] for x in rows))
json.dump(out,open('ray_thresholds.json','w'))
