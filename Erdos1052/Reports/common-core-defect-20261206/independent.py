# Independent integer residue enumeration, and root-exception impossibility checks.
from math import gcd
from itertools import combinations
import json

def strip(x,gamma):
    while x%gamma==0:x//=gamma
    return x

def prime(n):
    if n<2:return False
    d=2
    while d*d<=n:
        if n%d==0:return False
        d+=1
    return True

def main():
    stats=dict(residue_candidates=0,exact=0,nonexact=0,source_distinctness=0,odd_exception_sizes=0,even_root_checks=0)
    for b in (2,5):
        for g in range(1,17):
            L=b**g+1
            for d in range(0,4*g+5):
                q,r=divmod(d,g)
                # Smallest positive residue plus several multiples, and all
                # multipliers adjacent to b^d/L.
                base=(-pow(b,d,L))%L
                for j in range(5):
                    D=base+j*L;M=b**d+D
                    if D<=0 or gcd(M,b)!=1:continue
                    assert M%L==0
                    stats['residue_candidates']+=1
                    if D==1:
                        assert q%2==1 and r==0 and d>0;stats['exact']+=1
                    else:
                        assert D>=L-b**(g-1);stats['nonexact']+=1
        seen={}
        for d in range(1,301):
            x=strip(b**d+1,7-b)
            assert x not in seen, (b,d,seen.get(x))
            seen[x]=d;stats['source_distinctness']+=1
    # Arithmetic behind the odd-N exceptional configuration.
    for r in range(2,301,2):
        assert 3**r>=2**(r+1)+1;stats['odd_exception_sizes']+=1
    # Independent trial-divisor test of every small odd ordinary prime that
    # actually divides an even-index binary source.
    for p in range(3,2500,2):
        if p==5 or not prime(p):continue
        for N in range(2,302,2):
            if pow(2,N,p)==p-1:
                assert p%4==1 and (p+1)%4==2;stats['even_root_checks']+=1
    print(json.dumps(stats,sort_keys=True,indent=2))
if __name__=='__main__':main()
