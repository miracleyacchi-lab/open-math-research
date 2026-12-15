"""Finite checks of layout, incidence gates and exact arithmetic only. No tensor-rank computation."""
def gate(g,H,v):
    t=(g+H-v)//2
    return min((g-k)*(H-k)+k*v for k in {max(0,min(g,H,x)) for x in (t,t+1)})
ncase=[0,0]
ngates=[0,0]
for a in [*range(122,271),720,721,1000,2500,10000]:
    for A in range(8 if a>=720 else 120,a-1):
        unit=int(A<120)
        p=1 if unit else (A+9)//10
        delta=a-1-A
        g=a-5
        f=delta+2
        m=g//2
        for b in [a,a+1,2*a+5,a*a+1]:
            L=a+b-2
            d=b-1+delta
            E=L+d
            r=a*b-E
            assert E==2*L-A and b+(b-f)+(g+1)*(b-1)+1==r
            for c in sorted({(r-1)*L//(E+1)+1,r*L//E}):
                if not b<c<(a-1)*(b-1) or (a*b*c+L+c-1)//(L+c)!=r:
                    continue
                ncase[unit]+=1
                T=2*c-r
                sigma=r*L-c*E
                assert L*T==A*c-sigma and 0<=sigma<L+c
                assert (T+1)*(E+1)>(r-1)*(A-1) and r-1>=(a-4)*b and E+1<=4*b
                assert T>=p*p
                K,rem=divmod(T,p)
                parts=[(e,count) for e,count in [(p,K-rem),(p+1,rem)] if count]
                left=c-sum((L*e//A)*count for e,count in parts)
                assert left>=0
                labels=rows=gap=0
                lo=[]
                hi=[]
                for e,count in parts:
                    v,s=divmod(L*e,A)
                    V=v+bool(s)
                    up=min(left,count) if s else 0
                    left-=up
                    labels+=(2*v-e)*count+2*up
                    rows+=(v-e)*count+up
                    gap+=up*A-count*s
                    for w in sorted({v,V}):
                        n=2*w-e
                        h=w-e
                        assert w<=n and 2*n<=b and b*e-n>=n
                        assert m*h>f*e+A
                        assert b*e-n-w+1>A-2 and b-2>A-2
                        assert b*e-n+f*w-n-(n+g*h)==L*e-A*w==n*d-h*E
                        assert ((n+f-1)//f)<=w
                        if not unit:
                            assert h>=12 and 5*w>=A and 2*n<b
                        else:
                            assert w>=12 and h>=11
                    if s:
                        lo.append((v,2*v-e,s))
                        hi.append((V-e,2*V-e,A-s))
                assert labels+2*left==r and rows+left==r-c and gap+A*left==sigma
                for v,n,s in lo:
                    for H,N,chi in hi:
                        assert n+N+1<=b
                        cost=gate(g,H,v)
                        assert cost> s+chi-2 and cost>=(A-1 if unit else 2*A)
                        ngates[unit]+=1
print("Endpoint formats by regime (large alpha, unit):",ncase,"total",sum(ncase))
print("Ordered strict floor-ceiling gates:",ngates,"total",sum(ngates))
print("PASS: arithmetic only; no inference by extrapolating the finite check.")
