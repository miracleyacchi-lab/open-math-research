#!/usr/bin/env python3
def cd(n,d):return -(-n//d)
count=0; hits=set(); axes=[0,0]
for a in range(8,251):
    for m in range(a,1001):
        r=cd(a*m*m,a+2*m-2);D=r*(a+2*m-2)-a*m*m
        assert 3*r<m*m+2*m and 3*r<2*a*m-a*a+2*a
        for j,(A,B,C) in enumerate(((a,m,m),(m,a,m))):
            if A%2:continue
            p=A//2;s,l=divmod(r,p);L=B+C-2
            gate=2*(B*C-r)<=s*L
            assert 2<=s<=min(B,C) and gate==(D>=l*L)
            if l:
                u=a-s
                arithmetic=((m*m-1)%(p+m-1)==0 and (m*m-1)//(p+m-1)==s) if j==0 else (u>=1 and 2*u*m-s*(a-2) in (1,2))
                assert arithmetic==gate
                if gate:
                    assert l==1;hits.add((a,m));axes[j]+=1
            count+=1
assert (count,len(hits),axes)==(212393,584,[457,127])
print(count,len(hits),axes)
