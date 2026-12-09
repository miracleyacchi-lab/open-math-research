from functools import lru_cache

@lru_cache(None)
def rem_groups(g):
    t=g*(g-1)//2
    out=[()]
    for n in range(1,t):
        out.append(min((out[n-h*(h-1)//2]+(h,) for h in range(2,g+1) if h*(h-1)//2<=n),key=lambda q:(sum(q),len(q),q)))
    return out

def group_counts(D,g):
    assert D>=0 and D%2==0 and g>=2
    q,t=divmod(D//2,g*(g-1)//2)
    small=rem_groups(g)[t]
    return ((g,q),)+tuple((h,small.count(h)) for h in sorted(set(small)))

def group_stats(groups):
    return sum(g*n for g,n in groups), max([g for g,n in groups if n] or [1]),sum(g*(g-1)*n for g,n in groups)

def budget(a,m):
    assert a>=15 and a%2==1 and m>=a
    L=2*m-2;r=(a*m*m+a+L-1)//(a+L);v=m*m-r;sig=r*L-a*v;eps=v%2
    ends=list(range(3,a+1,2));N=[b*v//L for b in ends[:-1]]+[r]
    k=[N[0]]+[N[i]-N[i-1] for i in range(1,len(N))]
    S=[b*v-N[i]*L+eps for i,b in enumerate(ends[:-1])]+[0]
    assert all(0<=x<=L and x%2==0 for x in S)
    assert 0<=sig<a+L and sig>=eps
    assert 3*v-k[0]*L==S[0]-eps
    assert all(2*v-k[i]*L+S[i-1]==S[i] for i in range(1,len(S)-1))
    assert 2*v-k[-1]*L+S[-2]==eps-sig
    return r,L,v,sig,k,S

def verify(a,m,cap=None,details=False):
    r,L,v,sigma,k,S=budget(a,m)
    if not (m<=k[0] and 2*k[0]<=3*m-2):return False,('triple-range',k[0])
    Gprev=1; rows=[]
    for i,D in enumerate(S):
        if i and not 2<=k[i]<m:return False,('pair-range',i,k[i])
        if D==0: opts=[()]
        else:opts=[group_counts(D,g) for g in ([cap] if cap else range(2, min(12,m)+1))]
        accepted=False
        for groups in opts:
            B,G,S0=group_stats(groups)
            assert S0==D
            if D and B>k[i+1]:continue
            if D and r-B < (2*G+(i==0)-1)*(2*m-(2*G+(i==0)-1)):continue
            if i==0 and D and r-B<3*m+2:continue
            if i and r-B-k[i] < (m-k[i]+Gprev)**2-Gprev:continue
            accepted=True;rows.append((i,k[i],D,B,G,Gprev));Gprev=G;break
        if not accepted:return False,('no-choice',i,D,k[i],k[i+1] if D else 0,Gprev)
    return True,rows if details else None

if __name__=='__main__':
    for a in range(15,58,2):
        fails=[]
        for m in range(a,2*a):
            ok,reason=verify(a,m)
            if not ok:fails.append((m,reason))
        print(a,'fail',len(fails),fails[:4])
    for a in range(45,58,2):
        for m in range(2*a,10*a):
            ok,reason=verify(a,m,cap=4)
            assert ok,(a,m,reason)
    print('cap4 large-width controls pass')
    for a in (57,59,61,63,75,101,201,501,1001):
        for m in [a,a+1,2*a,3*a,a*a//2,a*a,10**7+1]:
            ok,reason=verify(a,m,cap=5)
            assert ok,(a,m,reason)
    print('cap5 arbitrary large-width controls pass')
