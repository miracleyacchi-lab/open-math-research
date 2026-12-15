from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction as F
from math import gcd
# States L satisfying C=c numerator/t, b=L+2-a.
# Linear inequalities in integer L, then congruence.
def ceildiv(a,b):return -((-a)//b)
def states(t,a,d,n):
    g=t*(t-1)-d; A=a-t; B=-a*(a-2)+g+n
    lo=max(2*a-2,d+2*t+1);hi=None
    # p L+q>=0
    inequalities=[(A-t,B+t*(a-3)),(t*(a-1)-A,t*((a-1)*(1-a)-1)-B),
       (A*g-t*n,B*g), ((t+A)-(A*g-t*n),B-B*g-t)]
    for p,q in inequalities:
        if p>0:lo=max(lo,ceildiv(-q,p))
        elif p<0:hi=min(hi,q//(-p)) if hi is not None else q//(-p)
        elif q<0:return None
    if hi is not None and hi<lo:return None
    v=gcd(A,t)
    if B%v:return None
    mod=t//v
    res=0 if mod==1 else (-B//v*pow(A//v,-1,mod))%mod
    lo+= (res-lo)%mod
    if hi is not None:
        hi-=(hi-res)%mod
        if hi<lo:return None
    return lo,hi,mod,A,B
def at(S,L,t):return (S[3]*L+S[4])//t
# exact affine minimum check with function integer at progression
def positive(S,f):
    lo,hi,step,_,_=S
    z=f(lo)
    if z<0:return False
    if hi is not None:return f(hi)>=0
    return f(lo+step)>=z
def smallgate(t,a,d,s,S,exception=False):
    l=t-s//2;den=l*(l-1);q=t-s;A=a-s
    for r in range(2,min(A,2*l-1)+1):
        delta=(2*l-r)**2//4
        # D original upper bound (not subtract exceptional crosses)
        if not positive(S,lambda L:(A-r)*(L+2-a-s-(t if exception else 0)-r)*den-(q*(L-2*t+q+1)+d+2*den)*delta-den):
            return False
    # at r>=2ell require A,B>=2ell so standard zero loss pays
    if S[0]+2-a-s-(t if exception else 0)<2*l or A<2*l:return False
    if exception and not positive(S,lambda L:t*(at(S,L,t)-1-A)-(L+2-2*s-t)):
        return False
    return True
@lru_cache(None)
def options(t,C,k):
    # dynamic subset sum candidates by (maximum short sum, lower prefix strength, max weight);
    # enumerate all via separate DP: best short subset and long subset then score choices.
    # t<=20 => conservative finite enumeration combination once per t and cached by C.
    out=[]
    if C==1:return [(1,)]
    for J in lists(t).get(C,[]):
        P=sum(w for w in J if 2<=w<=k)
        # score: all-short first, maximize P, then smaller max, then lexicographic
        out.append((J[-1]<=k,P,-J[-1],tuple(-w for w in J),J))
    out.sort(reverse=True)
    # Keep best per short sum/maximum/complete; diverse leading choices
    result=[]
    seen=set()
    for _,P,_,_,J in out:
        q=(P,J[-1],lower_gap(J))
        if q not in seen:
            result.append(J);seen.add(q)
        if len(result)>=100:break
    return result
def lower_gap(J):
    return max([w-1-sum(j for j in J if j<w) for w in J]+[0])
@lru_cache(None)
def lists(t):
    out=defaultdict(list)
    for bits in range(1<<(t-2)):
        J=(1,)+tuple(w for w in range(2,t) if bits&(1<<(w-2)))
        out[sum(J)].append(J)
    return out
# Conservative budget N available units as affine lower bound using floor
# actual >= floor((v-m-1)/2) - excluded. Instead use doubled units >= v-m-1-2*excluded.
def gate(t,a,d,n,S, want=False):
    g=t*(t-1)-d;u,q=divmod(n,t-1);eta=bool(q);m=u+eta;s=t-q
    C=(g+1)//2;k=(t-s//2-1) if eta else t-1
    # use clean one/two block per G25; full pairing Hall conservative v>=22
    if not positive(S,lambda L:at(S,L,t)-m-22):return None,'hall'
    if u and not smallgate(t,a,d,1,S):return None,'singleton'
    if q and not smallgate(t,a,d,s,S,not u):return None,'intermediate'
    if not u and q:
        if S[0]+2-a-t<2*t+2:return None,'columns'
        if C>q+1:return None,'capacity'
    # g=3/4 special paired donors in G27 (also valid otherwise for u>=1).
    if C==2:
        if S[0]+2-a-t<2*t+2:return None,'columns'
        Js=[(1,2)]
    else:
        Js=options(t,C,k)
    if not Js:return None,'J'
    for J in Js:
        # regular J contains unit (for C2, at most one leftover without it).
        # u0 isolate exceptional P; pure radials enough, then one bin and waste.
        excl=3 if not u else 2 if C==2 else 1
        def V(L):return at(S,L,t)-m
        def U2(L):return V(L)-m-1-2*excl
        if not u:
            if J[-1]>k:continue
            if not positive(S,lambda L:(V(L)-1)*(t-J[-1]-1)-(a-s)*t-2):continue
            if not positive(S,lambda L:U2(L)-2*(t-2)):continue
            return J,'exception'
        # all-short or no intermediate: aggregate lower weight inequality
        if not eta or J[-1]<=k:
            if all(positive(S,lambda L,w=w:U2(L)+2*V(L)*sum(j for j in J if 2<=j<w)-2*m*(w-1)) for w in J if w>1):
                return J,'allshort'
            continue
        # first fill intermediate from K; upper bound p <= (D_s+1)/(2P)+1
        P=sum(w for w in J if 2<=w<=k)
        if P==0:continue
        if not positive(S,lambda L:2*P*(V(L)-u-1)-(q*(L-2*t+q+1)+d+1)):continue
        # at most k-1 extra units to fill final block
        if not positive(S,lambda L:U2(L)-2*(k-1)-2*u):continue
        def left2P(L):return 2*P*(V(L)-1)-(q*(L-2*t+q+1)+d+1)
        if all(positive(S,lambda L,w=w:P*(U2(L)-2*(k-1))+left2P(L)*sum(x for x in J if 2<=x<w)-2*P*u*(w-1)) for w in J if w>1):
            return J,'long'
    return None,'packing'

def main(t0=14,t1=20):
    assert 6<=t0<=t1<=20
    for t in range(t0,t1+1):
        st=Counter();fails=Counter();rays=Counter();failsamp={};okmode=Counter();fs=[];covered=[]
        low=t*t//2-1 if t>=14 else 1
        for a in range(2*t+1,3*t):
          for d in range(low,t*(t-1)+1):
            g=t*(t-1)-d
            for n in range(1,2*g):
                S=states(t,a,d,n)
                if S is None:continue
                st['states']+=1
                J,reason=gate(t,a,d,n,S)
                if J:
                    st['ok']+=1;okmode[reason]+=1
                    if S[1] is None:st['ok_rays']+=1
                    covered.append((a,d,n,*S[:3],J,reason))
                else:
                    fails[reason]+=1;failsamp.setdefault(reason,(a,d,n,S))
                    if S[1] is None:rays[reason]+=1
                    fs.append((a,d,n,*S[:3],reason))
        print(t,dict(st),'ok modes',dict(okmode),'fails',dict(fails),'rays',dict(rays),'sample',failsamp,flush=True)
        import json
        with open(f't{t}.json','w') as f:json.dump({'t':t,'covered':covered,'failed':fs},f)
if __name__=='__main__':
 import sys
 main(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else []))
