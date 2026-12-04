"""Exact arithmetic and group-allocation replay, not a geometry verifier."""
n=0
strict=0
for D in range(2,70):
    for e in range(2,35):
        m=min(D,e)
        for g in range((D-1)//e+1):
            R=D-1-g*e
            for k in range(R+1):
                if k>(m-1)*(R-k): continue
                j=(k+m-2)//(m-1)
                assert j<=R-k
                rem=k
                groups=[]
                while rem:
                    t=min(rem,m-1);groups.append(t);rem-=t
                assert len(groups)==j and sum(groups)==k
                assert all(2<=t+1<=m for t in groups)
                assert 3+(R-k-j)+sum(t+1 for t in groups)==D-g*e+2
                a=D-g*e+2;p=2*e-1+e*k;q=D*(D-g*e-k)+g
                assert a+D*p+e*q-2==a*D*e
                assert (p*q)*(a+D*p+e*q-2)==a*(D*p)*(e*q)
                n+=1;strict+=2*k>R
print('GENERAL MIXED BUDGET AND GROUP ALLOCATION PASS',n,'beyond pair bound',strict)
