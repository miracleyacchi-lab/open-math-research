#!/usr/bin/env python3
"""Independent arithmetic regressions. No import from audit.py."""
import json
from math import gcd, prod
from fractions import Fraction
from pathlib import Path


def isprime(n):
    if n<2:return False
    d=2
    while d*d<=n:
        if n%d==0:return False
        d+=1
    return True


def factors(n):
    fs={}
    while n>1:
        for p in range(2,n+1):
            if p*p>n:p=n
            if n%p==0:break
        fs[p]=fs.get(p,0)+1;n//=p
    return fs


def oddpart(n):
    while n%2==0:n//=2
    return n


def main():
    expected=json.loads(Path(__file__).with_name('verification.json').read_text())
    gchecks=0
    for a in range(1,193):
        for c in range(1,193):
            g=gcd(a,c)
            assert gcd(pow(2,a)+1,pow(2,c)+1)==(pow(2,g)+1 if a% (2*g) and c%(2*g) else 1)
            gchecks+=1
    assert gchecks==expected['gcd_identity_checks']
    # Reconstruct each quotient directly from its divisor support, using a
    # Moebius product rather than the recursion in audit.py.
    def mu(n):
        fs=factors(n)
        return 0 if any(k>1 for k in fs.values()) else (-1)**len(fs)
    phi={}
    def cyclo(n):
        if n not in phi:
            v=Fraction(1)
            for j in range(1,n+1):
                if n%j==0:v*=Fraction(pow(2,j)-1)**mu(n//j)
            assert v.denominator==1
            phi[n]=v.numerator
        return phi[n]
    quotients=nonprime=0
    for a in range(1,193):
        s=oddpart(a);b=a//s
        for m in range(b,a,b):
            if a%m or (a//m)%2==0:continue
            d=m//b
            indices=[i for i in range(1,s+1) if s%i==0 and d%i!=0]
            z=Fraction(pow(2,a)+1,pow(2,m)+1)
            assert z.denominator==1 and z==prod(cyclo(2*b*i) for i in indices)
            fs=factors(s)
            assert (len(indices)==1)==(len(fs)==1 and isprime(a//m))
            nonprime+=len(indices)>1;quotients+=1
    assert quotients==expected['prime_quotient_packet_checks'] and nonprime==expected['explicit_nonprime_quotients']
    # Decode the required suffix positions from the actual quotient; obtain
    # h values from their gaps and verify every block endpoint separately.
    blocks=nodes=bad=0
    for b in (1,2,4,8,16,32,64):
        for r in range(5,38,2):
            for m in range(1,13):
                u=2*b*m;B=pow(2,b)+1
                K,rem=divmod(pow(2,u)-1,B);assert rem==0
                bits=bin(K)[2:]
                pos=[len(bits)-1-i for i,c in enumerate(bits) if c=='1']
                H=[u-pos[0]]+[j-k for j,k in zip(pos,pos[1:])]
                assert pos[-1]==0 and sum(H)==u
                assert H==([b+1]+[1]*(b-1))*m
                p=(pow(2,b*r)+1)//B
                for j,h in enumerate(H,1):
                    p=pow(2,h)*p-1;nodes+=1
                    if j%b==0:
                        n=r+2*j//b
                        assert p==((pow(2,b*n)+1)//B)
                        if not isprime(n):
                            # A proper odd divisor of n gives a proper divisor.
                            l=next(i for i in range(3,n,2) if n%i==0)
                            f=(pow(2,b*l)+1)//B
                            assert 1<f<p and p%f==0;bad+=1
                blocks+=1
    assert (blocks,nodes,bad)==tuple(expected[x] for x in ('block_cases','block_vertices','composite_intermediate_exponent_certificates'))
    # Recheck the special 3 obstruction arithmetically (not primality of Q).
    odd_controls=0
    for n in range(5,1025,2):
        p=(pow(2,n)+1)//3
        assert p%5 in (1,3) and (p+1)%8==4
        odd_controls+=1
    # Exact gap calculation for arbitrary downward-closed subsets of the
    # locally valid binary sources, using the recorded labels only after
    # reconstructing their factor-supply counts by full integer factorization.
    subsets=gaps=0
    controls=expected['local_binary_controls']
    for rec in controls:
        a,X,Y=rec['a'],rec['X'],rec['Y'];D=rec['ordinary'];n=len(D)
        assert all(isprime(p) and p not in (2,5) for p in D)
        supply=factors(pow(2,a)+1)
        H=T=0
        for p in D:
            fs=factors(p+1);H+=fs.get(2,0);T+=fs.get(5,0)
            for q,k in fs.items():supply[q]=supply.get(q,0)+k
        assert {p:k for p,k in supply.items() if p not in (2,5)}=={p:1 for p in D}
        assert H+Y==a and supply.get(5,0)==X
        for j in range(1<<n):
            P=[p for i,p in enumerate(D) if (j>>i)&1]
            S=sorted(set(D)-set(P));r=len(S)
            if not S:continue
            if any(q in S for p in P for q in D if (p+1)%q==0):continue
            f=prod((Fraction(p+1,p) for p in P),start=Fraction(1))
            A=Fraction(5**X,2**Y)/f
            Hc=sum(factors(p+1).get(2,0) for p in P)
            assert A.denominator==pow(2,Y+Hc)
            ps=1;pf=Fraction(1)
            for p in S:
                assert A-pf>=Fraction(1,A.denominator*ps)
                assert p<(2*r+3)*A.denominator*ps
                ps*=p;pf*=Fraction(p+1,p);gaps+=1
            assert A-pf==pf/pow(2,a)
            assert pow(2,a-1)<A.denominator*ps
            subsets+=1
    assert (subsets,gaps)==(expected['downward_closed_cut_checks'],expected['rational_gap_checks'])
    print(json.dumps({'status':'INDEPENDENT_SUPPORT_EXTENSION_CONTROLS_ACCEPTED','gcd_checks':gchecks,'quotient_checks':quotients,'block_cases':blocks,'block_vertices':nodes,'composite_intermediate_certificates':bad,'odd_quotient_residue_controls':odd_controls,'downward_closed_cuts':subsets,'gap_checks':gaps,'scope':'Exact arithmetic regressions; universal theorem is the paper proof. No actual H2 solution or full H2 verification.'},indent=2))
if __name__=='__main__':main()
