"""Independent residue/product-gcd enumeration and meet-in-middle sum bound."""
from bisect import bisect_left
from math import gcd, lcm
from itertools import product
T=8; D=2**T; L=(3,5,7,11,13); P=3*5*7*11*13; M=lcm(P,2,4,6,10,12)
def prefixes(m,t):
    # Work with m lifted into actual m>=20, use direct normalized intercept.
    m+=M
    if gcd(m+t,P)!=1:return set()
    if gcd(pow(2,m+t,P)-1,P)!=1:return set()
    stack=[(t,1,1<<(T-t))]; ans=set()
    while stack:
        z,c,v=stack.pop(); ans.add(v)
        for zz in range(z+1,T+1,2):
            cc=(c<<(zz-z))+1
            if gcd(pow(2,m+zz,P)-cc,P)==1:
                stack.append((zz,cc,v+(1<<(T-zz))))
    return ans

def sums(groups):
    s={0}
    for g in groups:s={a+b for a in s for b in g if a+b<D}
    return s

def main():
    total=eligible=0; best=0
    for m in range(M):
        if m%4 or m%3!=1 or m%5 not in (0,2,3):continue
        total+=1
        opts=[prefixes(m,t) for t in range(1,T,2)]
        if not opts[0]:continue
        eligible+=1
        for o in opts[1:]:o.add(0)
        A=sums(opts[:2]);B=sorted(sums(opts[2:]))
        for v in A:
            i=bisect_left(B,D-v)-1
            if i>=0:
                best=max(best,v+B[i])
                assert v+B[i]<=250,(m,v,B[i])
    assert (M,total,eligible)==(60060,3003,2160)
    print('M',M,'residues',total,'eligible',eligible,'max',best,'gap',D-best,'PASS')
if __name__=='__main__':main()
