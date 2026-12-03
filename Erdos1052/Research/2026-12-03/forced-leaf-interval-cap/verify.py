#!/usr/bin/env python3
"""Independent exact checks: source quotients and integer cross multiplication."""
from math import gcd, prod
import json
from fractions import Fraction

# Generate the ordinary small primes via sieve, independent of trial primality in audit.py.
S=[True]*258; S[0]=S[1]=False
for p in range(2,len(S)):
    if S[p]:
        for k in range(p*p,len(S),p): S[k]=False
PR=[i for i in range(len(S)) if S[i]]


def check_gap(M,i,C):
    u=1<<M; A=4<<i; B=3<<C
    # gamma=3/A-2/B; verify the sufficient rational inequality.
    assert u*(3*B-2*A)>=2*A*B
    # (1+y)(1-S0)(1-alpha*y)(1-beta*y)>1, cross-multiplied.
    assert (u+1)*(u**3-u-1)*(A*u-A+3)*(B*u-2) > u*(u**3-u)*(A*u)*(B*u)


def run():
    out={"negative_normalizations":0,"forced_primary_leaves":0,
         "path_product_identities":0,"first_parent_envelopes":0,"positive_packet_envelopes":0,"odd_forced_run_envelopes":0,
         "even_collision_envelopes":0,"base_collision_congruences":0,
         "primorial_offset_divisors":0,"three_parent_envelopes":0,
         "mod11_parent_obstructions":0,"q3_multiplicity_controls":0}
    for b in (2,4,8,16,32):
        Q={1:(1<<b)+1}
        for d in range(3,122,2):
            D=prod(v for f,v in Q.items() if d%f==0)
            q,r=divmod((1<<(b*d))+1,D); assert not r
            Q[d]=q
            factors=[p for p in PR if d%p==0]
            c=d//prod(factors); M=b*c
            if M<6 or len(factors)%2!=1: continue
            phi=sum(gcd(j,d)==1 for j in range(1,d+1))
            den=1<<(b*phi); u=1<<M
            # R=q/den, S0=1/(u^3-u). Verify bounds with integer products.
            assert q*(u+1)*(u**3-u)>=den*u*(u**3-u-1)
            assert q*(u+1)*(u**3-u-1)<=den*u*(u**3-u)
            assert 2*q>den and q<den and den*u<q*(u+2) and 3*(u+2)<4*u
            out['negative_normalizations']+=1
    for M in range(6,162,2):
        u=1<<M
        assert (u+1)*(u**3-u-1)*(3*u-1)>u*(u**3-u)*3*u
        out['forced_primary_leaves']+=1
        check_gap(M,1,1);out['first_parent_envelopes']+=1
        assert 63*(u+1)*(u**3-u)<64*u*(u**3-u-1)
        assert 63*160>313*32
        out['positive_packet_envelopes']+=1
        for i in range(1,25):
            p=1+(1<<(i-1))*((1<<(M+1))-2)
            fnum=1<<(M+i)
            # Compare prefix product fnum/p times (8p)/(8p-2) to 1/(1-alpha*y).
            A=4<<i
            assert fnum*8*p*(A*u-A+3)==p*(8*p-2)*A*u
            out['path_product_identities']+=1
        for C in range(3,M-4,2):
            check_gap(M,C,C);out['odd_forced_run_envelopes']+=1
    for k in range(1,8):
        b=1<<k; i=2*b-2; fb=(1<<b)+1
        for c in range(3,40,2):
            M=b*c
            check_gap(M,i,i+1);out['even_collision_envelopes']+=1
            assert ((1<<M)+1)%fb==0 and ((1<<(2*b))-1)%fb==0
            p=1+(1<<(i+1))*((1<<M)-1)
            assert p>fb and p%fb==0
            out['base_collision_congruences']+=1
        pp=prod(p for p in PR if 3<=p<2*b)
        for c in range(3,2*b,2):
            g=gcd(c,pp)
            assert g>1 and (b*pp+c)%g==0 and b*pp+c>g
            out['primorial_offset_divisors']+=1
    for M in range(12,602,12):
        check_gap(M,3,3);out['three_parent_envelopes']+=1
        if M%5==3:
            assert (M+4)%10==2 and 2**2%11==15%11
            assert ((1<<(M+4))-15)%11==0
            out['mod11_parent_obstructions']+=1
    for k in range(3,65):
        for m in range(1,201):
            # l=j-1 must be congruent to k-1 mod 4. Count in [1,m-1] explicitly.
            l0=(k-2)%4+1
            count=max(0,1+(m-1-l0)//4)
            assert count<=(m+2)//4
            charged=m-count
            assert charged>=1+3*(m-1)//4 and 3*m<=4*charged+2
            out['q3_multiplicity_controls']+=1
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':run()
