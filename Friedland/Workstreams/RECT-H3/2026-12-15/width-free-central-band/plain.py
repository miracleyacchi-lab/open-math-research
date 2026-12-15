"""Exact integer gate checks; not a tensor-rank certificate."""
counts=[0,0,0,0]
checks=0
for a in [*range(5,171),719,720,721,999,1000,1001,4000]:
    for A in sorted(set([*range(3,min(124,a-1)),a-2])):
        f=a+1-A
        g=a-5
        m=g//2
        for b in sorted(set(max(a,x) for x in [a,a+1,2*a-5,2*a-3,2*a-1,2*a,A*A-a+1,A*A-a+2,A*A-a+3,a*a+1])):
            L=a+b-2
            E=2*L-A
            r=a*b-E
            v,s=divmod(L,A)
            n=2*v-1
            if A>=4:
                assert n+2<=b
            if A==3:
                assert (n+2<=b)==(b>=2*a-1-2*s)
            for c in sorted({(r-1)*L//(E+1)+1,r*L//E}):
                if not b<c<(a-1)*(b-1) or (a*b*c+L+c-1)//(L+c)!=r:
                    continue
                if v>=A and n+2<=b:
                    counts[0]+=1
                    T=2*c-r
                    J=c-v*T
                    assert T>=0 and J>=0 and A*J==s*T+r*L-c*E
                    assert T*n+2*J==r and T*(v-1)+J==r-c
                    assert f>=3 and f*(v-1)>=n
                    assert max(0,f-n-2)<=b-n-2
                    assert f<=n or m*(v-1)>f-n
                    assert f*v-n+b-n-n-g*(v-1)==s
                    assert b-n+min(n,f)-v>=s+1
                    H=A-(3 if f==3 else 2)
                    assert g-max(f-4,0)==H and H>=0
                    for r0 in range(A-H+1):
                        assert v-r0>=H
                        checks+=1
                elif A>=120 or (A>=8 and a>=720):
                    counts[1]+=1
                elif A==3 and a>=1000:
                    assert b<2*a and a*c>=50*b*b
                    counts[2]+=1
                else:
                    assert (A==3 and a<1000 and (v<3 or n+2>b)) or (4<=A<120 and a<720 and L<A*A)
                    counts[3]+=1
print("Sampled endpoints (plain, two classes, LINEAR_50, outside these routes):",counts)
print("Pure affine quotient dimension checks:",checks)
print("PASS. Finite arithmetic only. No extrapolation or literal tensor-rank checks.")
