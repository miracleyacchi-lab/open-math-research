from fractions import Fraction as F
from gates import states
from search import choose
import json

def loss(K,r):
    k=sum(K)
    if not k:return F(0)
    if len(K)==1:
        return F(2*k-min(3,k),2*k) if r==2 else F(max(0,2*k-(2*r-1)),2*k)
    ell=max(K)+1
    return F(max(0,2*ell-r)**2//4,ell*(ell-1))

def verify(t,a,d,n,ans):
    w,h,J,K,KA,KB=ans
    u,q=divmod(n,t-1); A=a-(t-q)
    assert 2*h+w==d and 0<=w<=t*(t-1)//2
    assert sum(J)==t*(t-1)//2-h and 1 in J
    assert set(K)<=set(J) and sum(K)==w
    assert set(KA)<=set(J)-set(K) and set(KB)<=set(J)
    if not u and q:assert h>=(t-q)*(t-q-1)//2
    if w:
        from search import subsets
        for z in {(w-1)//2,(w+1)//2} if w%2 else {w//2}:
            assert any(sum(M)==z and set(M)<=set(J) for M in subsets(t))
    rate=F(a-t,t); va=rate/2 if w else 0;vb=rate-va
    margin=va*sum(KA)+vb*sum(KB)-F(q,2)
    assert margin>=F(1,2*t)
    gap=100
    if q:
        for KK in (KA,KB):
            assert loss(KK,A)==0
            for r in range(2,A):
                gap=min(gap,A-r-q*loss(KK,r))
                assert A-r-q*loss(KK,r)>=1
    return margin,gap

out=[]
for t,aa in [(3,range(7,15)),(4,range(9,12)),(5,range(11,15))]:
    count=ray=0;maxhi=0;minmargin=F(100);mingap=100
    for a in aa:
        for d in range(1,t*(t-1)):
            g=t*(t-1)-d
            for n in range(1,(a*g+t-1)//t):
                S=states(t,a,d,n)
                if not S:continue
                count+=1
                if S[1] is not None:
                    maxhi=max(maxhi,S[1]);continue
                ray+=1
                ans=choose(t,a,d,n)
                assert ans is not None,(t,a,d,n,S)
                margin,gap=verify(t,a,d,n,ans)
                minmargin=min(minmargin,margin);mingap=min(mingap,gap)
                out.append([t,a,d,n,*S,ans,str(margin),str(gap)])
    assert maxhi<100000
    print('t',t,'nonempty',count,'unbounded',ray,'max bounded upper endpoint',maxhi,'min capacity slope margin',minmargin,'min nonzero-rank geometric slope gap',mingap)
json.dump(out,open('ray_witnesses.json','w'),indent=1)
print('total verified unbounded classes',len(out))
print('PASS: exact finite coefficient enumeration, not full tensor rank testing')
