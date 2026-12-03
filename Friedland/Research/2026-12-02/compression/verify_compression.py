from math import ceil

def ceildiv(x,y): return (x+y-1)//y

def target(a,b,c): return ceildiv(a*b*c,a+b+c-2)

def upper(k,s,t):
    s,t=sorted((s,t))
    return s if k==1 else min(k*s,ceildiv(k*t,2))

def exclusion(p,s,t,r):
    return max([0]+[k for k in range(1,p) if r-upper(k,s,t)+1>k*(p-k)])

def matrix_baseline(p,s,t,r):
    # For any nonzero contraction at a marked point, a matrix in (p-1)x(q-1)
    # must satisfy r-1 general rank-one evaluations. Projective dimension
    # of rank <= k is k*(p+q-2-k)-1, for k <= min(p-1,q-1).
    def one(q):
        return next((k for k in range(1,min(p,q)) if k*(p+q-2-k)>r-1),min(p,q))
    return max(one(s),one(t))

formats=axes=improved=full_short=full_short_new=0
for a in range(3,21):
    for b in range(a,36):
        for c in range(b,min((a-1)*(b-1),80)+1):
            r=target(a,b,c)
            assert r>=c
            formats+=1
            for p,s,t in [(a,b,c),(b,a,c),(c,a,b)]:
                k=exclusion(p,s,t,r)
                assert 0<=k<p
                old=matrix_baseline(p,s,t,r)
                axes+=1
                improved+=k+1>old
                if p==a and (s,t)==(b,c) and k==a-1:
                    # Count short axis once, separately below instead.
                    pass
            k=exclusion(a,b,c,r)
            if k==a-1:
                full_short+=1
                full_short_new+=matrix_baseline(a,b,c,r)<a
print('INTEGER_FORMATS',formats,'AXIS_TESTS',axes,'IMPROVED_OVER_MARKED_MATRIX_RANK_BASELINE',improved)
print('FULL_SHORT_AXIS_CASES',full_short,'FULL_SHORT_BEYOND_BASELINE',full_short_new)

# The square threshold is derived algebraically, not inferred from this test.
count=0
for a in range(3,101):
    start=max(a,ceildiv(a*a+2*a-6,2))
    for m in [start,start+1,start+2,start+13,2*start,10*start,10**9+1]:
        r=target(a,m,m)
        assert r-upper(a-1,m,m)+1>a-1,(a,m,r)
        count+=1
print('SQUARE_THRESHOLD_ARITHMETIC_CHECKS',count)
for a,b,c in [(7,29,29),(7,30,31),(7,100,115),(8,37,37),(20,21,22),(50,51,52),(100,101,102),(100,100,101)]:
    r=target(a,b,c)
    print('FORMAT',a,b,c,'r',r,'short_rank_at_least',exclusion(a,b,c,r)+1,'matrix_baseline',matrix_baseline(a,b,c,r))
