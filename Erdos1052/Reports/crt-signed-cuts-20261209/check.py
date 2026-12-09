#!/usr/bin/env python3
"""Exact regression for simultaneous 2/5-adic signed cuts (not proof by testing)."""
from fractions import Fraction
from itertools import combinations, product
from math import prod
from collections import Counter
from sympy import factorint, isprime


def val(n, p):
    assert n != 0
    n = abs(n); e = 0
    while n % p == 0: n //= p; e += 1
    return e


def least_shift(Q, C, B, gamma, S):
    M = gamma ** S
    j = ((C-Q) * pow(B, -1, M)) % M if M > 1 else 0
    if C >= 0 and j == 0: j = M
    assert j >= 0 and C-j*B < 0
    assert (C-j*B-Q) % M == 0
    return j


def get_forest(Q):
    fc = factorint(Q, limit=10000)
    if any(not isprime(p) for p in fc): return None
    c = int(fc.pop(5, 0))
    if 2 in fc or any(e != 1 for e in fc.values()): return None
    roots = tuple(map(int, sorted(fc)))
    rows = {}; parent = {}; todo = [(p, None) for p in roots]
    while todo:
        p, par = todo.pop()
        if p in parent or p < 3 or p == 5 or not isprime(p): return None
        parent[p] = par
        f = factorint(p+1, limit=10000)
        if any(not isprime(q) for q in f): return None
        w = int(f.pop(2, 0)); h = int(f.pop(5, 0))
        if w < 1 or any(e != 1 for e in f.values()): return None
        ch = tuple(map(int, sorted(f)))
        rows[p] = (w, h, ch)
        todo.extend((q,p) for q in ch)
    F = prod((Fraction(p+1,p) for p in rows), start=Fraction(1))
    W = sum(x[0] for x in rows.values()); H = sum(x[1] for x in rows.values())
    if F >= 2 or not roots: return None
    assert Q*F == 2**W*5**(H+c)
    return roots, rows, parent, c, F


def walk_anc(p, parent):
    while parent[p] is not None:
        p = parent[p]; yield p


def cuts(roots, rows, parent):
    nodes = sorted(rows)
    anc = {p:set(walk_anc(p,parent)) for p in nodes}
    for length in range(1, min(4,len(nodes))+1):
        for A in combinations(nodes, length):
            if any(p in anc[q] or q in anc[p] for p,q in combinations(A,2)): continue
            for signs in product((-1,1),repeat=length):
                if signs.count(-1)%2: yield dict(zip(A,signs)),anc


def cut_stats(roots, rows, parent, c, cuts, anc):
    hidden = {p for p in rows if p in cuts or anc[p].intersection(cuts)}
    visible = set(rows)-hidden
    wU = sum(rows[p][0] for p in hidden); hU = sum(rows[p][1] for p in hidden)
    wV = sum(rows[p][0] for p in visible); hV = sum(rows[p][1] for p in visible)
    r = sum(e==-1 for e in cuts.values()); r0 = sum(cuts.get(p)==-1 for p in roots)
    def tr(p):
        if p in cuts: return cuts[p]
        w,h,ch = rows[p]
        return 2**w*5**h*prod(tr(q) for q in ch)-1
    R = 5**c*prod(tr(p) for p in roots)
    Q = 5**c*prod(roots)
    s2 = min(sum(rows[q][0] for q in anc[p])+val(p-e,2) for p,e in cuts.items())
    s5 = c+min(sum(rows[q][1] for q in anc[p])+val(p-e,5) for p,e in cuts.items())
    K = wU-r+r0
    assert K>=0 and R<0
    assert (Q-R)%(2**s2*5**s5)==0
    assert -R <= 2**(wV+r-r0)*5**(hV+c)
    return R,s2,s5,K,hU


def quotient_controls():
    cnt = Counter(); examples = []
    for beta in (2,5):
        gamma = 7-beta
        for m in range(1,9):
            for t in (3,5,7,9,11):
                if m*t>48: continue
                D=(t-1)*m; Q=(beta**(t*m)+1)//(beta**m+1)
                forest=get_forest(Q); cnt['quotient_candidates']+=1
                if forest is None: continue
                roots,rows,parent,c,F=forest
                assert beta==2 or c==0
                cnt[f'admissible_beta{beta}']+=1
                for A,anc in cuts(roots,rows,parent):
                    R,s2,s5,K,hU=cut_stats(roots,rows,parent,c,A,anc)
                    cnt['actual_signed_cuts']+=1
                    T0,S0=(s2,s5) if beta==2 else (s5,s2)
                    for T in range(1,T0+1):
                        B=beta**T; k=min(t-1,(T-1)//m); C=sum((-beta**m)**i for i in range(k+1))
                        assert abs(C)*beta<=B and (Q-C)%B==0
                        for S in range(S0+1):
                            j=least_shift(Q,C,B,gamma,S)
                            # For k odd, j may be zero. No fake positivity.
                            actual=(C-R)//B
                            assert (C-R)%B==0 and j<=actual
                            assert (j*B-C)*2**K*5**hU < 2*beta**D
                            baseline=min(S,c if beta==2 else 2)
                            jbase=least_shift(Q,C,B,gamma,baseline)
                            assert j>=jbase
                            if j>jbase:
                                cnt['strict_CRT_improvements']+=1
                                if len(examples)<4: examples.append((beta,m,t,T,S,jbase,j,tuple(sorted(A.items()))))
                            if k%2==0:
                                N=t-1-k
                                s=S if N==0 else min(S,val(Q-C,gamma))
                                assert j>=gamma**s
                                if beta==5 and N:
                                    assert val(Q-C,2)==1+val(m,2)+val(N,2)
                            cnt['exact_cut_inequalities']+=1
    print('quotient_controls',dict(sorted(cnt.items())))
    print('strict_examples',examples)


def arithmetic_controls():
    # Independent brute least-shift test, including j=0 with negative centered residue.
    cnt=Counter()
    for beta in (2,5):
        gamma=7-beta
        for m in range(1,11):
            for t in (3,5,7,9,11,13,17,33):
                Q=(beta**(m*t)+1)//(beta**m+1)
                for T in range(1,(t-1)*m+3):
                    B=beta**T;k=min(t-1,(T-1)//m);C=sum((-beta**m)**i for i in range(k+1))
                    assert abs(C)*beta<=B and (Q-C)%B==0
                    for S in range(0,5):
                        M=gamma**S;j=least_shift(Q,C,B,gamma,S)
                        # enumerate possible residue shifts without modular inverse
                        alt=next(i for i in range(M+1) if C-i*B<0 and (C-i*B-Q)%M==0)
                        assert j==alt
                        cnt['least_shift_profiles']+=1
                        if j==0: cnt['zero_shift_profiles']+=1
                        if k%2==0:
                            N=t-1-k
                            s=S if N==0 else min(S,val(Q-C,gamma))
                            assert j>=gamma**s
                            if N and beta==5: assert val(Q-C,2)==1+val(m,2)+val(N,2)
                            if N and beta==2:
                                expected = val(m,5)+val(N,5)+1 if m%4==0 or (m%2==1 and N%4==0) else val(N,5) if m%4==2 else 0
                                assert val(Q-C,5)==expected
                            cnt['valuation_profiles']+=1
    print('arithmetic_controls',dict(sorted(cnt.items())))


def full_source_controls():
    cnt=Counter()
    for beta in (2,5):
        for n in range(1,32):
            Q=(beta**n+1)//(1 if beta==2 else 2)
            forest=get_forest(Q)
            if forest is None: continue
            roots,rows,parent,c,F=forest
            cnt[f'admissible_full_beta{beta}']+=1
            for A,anc in cuts(roots,rows,parent):
                R,s2,s5,K,hU=cut_stats(roots,rows,parent,c,A,anc)
                if beta==2:
                    for T in range(1,min(n,s2)+1):
                        B=2**T
                        for S in range(s5+1):
                            J=(-2**(n-T))%5**S or 5**S
                            assert (1-J*B-Q)%5**S==0
                            assert (1-R)%B==0 and J<=(1-R)//B
                            assert (B*J-1)*2**K*5**hU<2*(2**n+1)
                            cnt['full_binary_inequalities']+=1
                else:
                    for T in range(1,min(n,s5)+1):
                        B=5**T
                        for S in range(1,s2+1):
                            J=(-pow(5,n-T,2**(S+1)))%2**(S+1)
                            assert J>0 and J%2
                            assert (1-2*R)%B==0 and J<=(1-2*R)//B
                            assert (B*J-1)*2**K*5**hU<2*(5**n+1)
                            cnt['full_five_inequalities']+=1
                            if (n-T)%2**(S-1)==0:
                                assert J==2**(S+1)-1
                                assert 2**(K+S)*5**(T+hU)<2*(5**n+1)
                                cnt['full_five_maximal_shift']+=1
    print('full_source_controls',dict(sorted(cnt.items())))

if __name__=='__main__':
    arithmetic_controls(); quotient_controls(); full_source_controls(); print('PASS')
