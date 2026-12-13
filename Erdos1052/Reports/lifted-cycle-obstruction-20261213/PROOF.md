# No lifted low-defect binary cycles on prime unary paths (2026-12-13)

Paper-level elementary partial result. Exact target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and R2.H1/H2. Initial main bbfd0bec9a5404802a7d59a2d821e7312bca69c4; ledger blob 180910ef76642709ebd78dec844c2739eb46ff17. Workflow, verification, parent/R2 exact Lean definitions read (official blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8/f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6). Both e parities and 8|e sibling; e>=41, all official residue exclusions, 8 not dividing e and three forbidden divisors of e retained for original H2. PR42923/169273 merged reductions, not child proofs. Credit prior exact-denominator-order-20261208, first-fork-simultaneous-20261208, exception-only-rank-20261213 and preceding local global_return_blocks report. New: a lower-modulus lift forbids even ONE full low pure period by parity of heights, no charge, defect or side-prime bound.

## Exact state
Inherited actual binary unary prefix equation A*p=2^k+d, A odd, gcd(A,d)=1. A is remaining foreign transfer times other frontier primes. Pure step p'=2^h*p-1 gives d'=2^h*d-A, k'=k+h, A fixed. For 0<d,d'<A, unique h satisfies A<2^h*d<2A. This is first return to odd residues of ordinary doubling modulo A. Hence complete low period has cumulative height P=ord_A(2) and visits each odd residue of that unit orbit once. A=1 has no low state.

Any increasing odd-prime chain p'=2^h*p-1 has <=2 even h: p>3 with p=1 mod3 forces odd h and p'=1 mod3; p=2 mod3 forces even h and p'=1 mod3. Only first prime may be 3, whose successor is 2 mod3; first edge may be even. So >=3 even jumps excludes a complete period, with no assumption on supply of 3.

## Lift lemma
Let q^w||A for odd prime q, T=A/q^w, P0=ord_T(2) (ord_1=1), D=ord_q(2), s=v_q(2^D-1), c=s+v_q(P0). LTE and CRT give ord_A(2)=lcm(P0,D*q^max(0,w-s)). If q>=5 and w>c, take N=q, M=A/q. If q=3 and w>c+1, take N=9, M=A/9. Then q|M and P=N*K, K=ord_M(2). Projection of any unit orbit modulo A gives a unit orbit modulo M, length K; every reduced residue x (1<=x<M) has all N lifts x+jM, 0<=j<N, in the original orbit (distinct orbit points, exactly N visits per projected state). Odd lifts in (A/4,A/2) begin h=2, those in (A/16,A/8) begin h=4, etc. All endpoints strict (A odd).

q>=11: h=2 interval length q*M/4>2M, odd fiber points spaced 2M, so at least one per fiber. K>=ord_q(2)>=4.

q=7: t=x/M, interval 7/4<j+t<7/2. For t<1/2, j=2,3 work; for t>3/4, j=1,2 work; for 1/2<t<3/4, j=2 works iff x odd. Cyclic digits b_i=floor(2*x_i/M) of doubling orbit satisfy x_i mod2=b_(i-1). Failure occurs only at pattern (b_(i-1),b_i,b_(i+1))=010, hence failures nonconsecutive. K multiple3, if >=6 at least3 successful fibers. If K=3 then M divides7, contains7, A=49. Orbit {3,6,5} supplies three h=2 fibers; orbit {1,2,4} supplies two (x=1,2) and d=1 gives h=6.

q=5: 5/4<j+t<5/2. For t<1/4, j=2 works iff x odd; for 1/4<t<1/2, j=1,2 work; for t>1/2, j=1 works iff x even. Thus each 0-to-1 or 1-to-0 digit transition gives an h=2 fiber, as does pattern 001 centered on its second digit. Both digits occur since 0<t<1. >=2 zero runs give >=4 transitions; one zero run of length>=2 gives two transitions and one 001. Remaining word has one zero and K-1 ones. Repeating numerator 2^K-1-2^j coprime to odd 2^K-1, so reduced denominator M=2^K-1. Rotate to residue x=M-2^(K-1)=2^(K-1)-1, odd. Since K>=4 (5|M), 5/16<x/M<5/8. Lift d=x lies in (A/16,A/8), supplies h=4 distinct from the two h=2 starts.

q=3: N=9 gives interval length 9M/4>2M, hence >=1 odd h=2 start per fiber. If K>=3 done; K=2 implies M=3,A=27. Order18, full unit orbit, odd starts 7,11,13 yield h=2.

Therefore any complete low pure period on an increasing odd-prime chain satisfies
w <= s_q + v_q(ord_(A/q^w)(2)) + 1_(q=3)
for EVERY odd prime q dividing A. No hypothesis on number/values of prime factors.

## Applications
Single-five A=5^w T, T squarefree ordinary frontier side product. Since s_5=1, w<=1+v5(ord_T(2)). For w>=1, ord_A(2)=lcm(4,ord_T(2)); T=1 excludes even one complete period for w>=2. If w>=2, some actual side prime r|T satisfies 5^(w-1)|r-1, so r>=2*5^(w-1)+1. For fixed L at most L-1 side primes, but their size/order need not be bounded. If w violates inequality, cumulative height of low pure stretch <ord_A(2), not absolute.

For all UPN binary sources, ord_T divides lcm_{r^f||T}(r^(f-1)*(r-1)). Thus if w_q>s_q+1_(q=3), some larger actual prime r|A has q^(w_q-s_q-1_(q=3))|r-1. Joint necessary divisor bound A | (prod_{q|A}q^(s_q+1_(q=3)))*lcm_{r|A}(r-1). Largest q>=5 has exponent <=s_q, one for non-Wieferich q. Applies to moving repeated odd bases, even 3 repeated. Synthetic A=825=3*11*25 orbit with d=A-2 has two even jumps; parity alone cannot force w<=1, not an actual UPN chain.

## Status
Exact local Python accelerated traversal (182 lifted moduli,855 cycles,108556 odd states,217112 fiber points,32730 binary words), independent Node ordinary doubling (2500 moduli,262 lifts,3647 orbits,1994320 steps,94 orbits with <=2 even jumps). Both executed twice, respective outputs identical; synthetic arithmetic only. No absolute L,K,a,e bound; incomplete periods, high states, growing side-order support and foreign transfers remain. No node closed, no Lean/kernel/checker/submission. Full tree/PR/lease/priority audit and exact allocation timing incomplete.
