# Row-wise congruence frontier divisibility; linear even-exponent bound
2026-12-15 JST. Continuation of congruence-frontier-bound-20261215. An elementary stronger local theorem: replace the previous cubic bound on a layer by an exact divisibility involving only ONE vertex (or a gcd of vertices), and the previous ninth-power aggregate by a linear bound for even binary exponent. The argument also applies to the five source. No absolute parameter-independent bound, Lean proof, or official H2 closure.

## 1. Setting and source packets
Let n=2^a 5^e prod_P p be unitary perfect, a,e>=1, P distinct ordinary primes outside {2,5}. Then
(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p.
Unique ordinary supply makes the ordinary prime descendants of disjoint source factors disjoint complete forests. Write each row p+1=2^h_p 5^w_p prod(children), h_p>=1,w_p>=0.

For beta in {2,5}, let E=a if beta=2 and E=e if beta=5. Write E=b*u, b=2^t, u odd. Select the base Q0=beta^b+1 (M0=b), and for each odd prime q|u the highest prime power d=q^j|u, with M=b*d, m=M/q, Q=(beta^M+1)/(beta^m+1). These integer numerator factors divide beta^E+1, with pairwise disjoint ordinary supports. The same reasoning applies to each intermediate prime-power layer, if selected instead.

For every ordinary root p of Q, ord_p(beta)=2M: the order divides 2M but not M; if the odd part is smaller than q^j, it divides 2m and p divides the denominator too, violating ordinary multiplicity one. For Q0 the same order statement follows directly from b dyadic. In particular p=1 mod 2M.

For beta=5 the quotient is odd and coprime to 5, the base has v2=1 and ordinary root product Q0/2>1. For beta=2, a prime-power quotient is odd. If b=1 or b>=4, it is 5-free; if b=2, LTE for 4^d+1 shows its five valuation is 1 when q=5 and 0 otherwise. In this last case M>=10, m>=2, so Q>5. Thus every quotient has an ordinary root. The only empty base ordinary forest is beta=2,b=2,Q0=5; all other bases have an ordinary root.

## 2. Row congruence and a single-row divisor
For every packet choose its root-connected full-modulus cut G: retain roots and precisely those descendants whose entire path from a root lies in residue 1 mod 2M. For p in G, let C_p be retained children, U_p the product of immediate children outside G. Define
    B_p = 2^(h_p-1) 5^w_p U_p = (p+1)/(2 prod_{s in C_p} s).
Every B_p is a positive integer; since p and all C_p are 1 mod 2M, we have
    B_p == 1 (mod M).                                  (1)
Unlike the earlier abundance gap, this holds for EACH row, not merely for their product. A nonempty cut has a terminal vertex p, hence B_p=(p+1)/2>1. Let
    g(Q)=gcd_{p in G, B_p>1} (B_p-1).
Then g(Q)>0, and
    M | g(Q),  M <= g(Q) <= min_{B_p>1}(B_p-1).          (2)
The cut can have arbitrary size, charge and branching. All B_p=1 rows can be discarded. In the exceptional empty base beta=2,b=2 use g(Q0)=4=Q0-1, divisible by M0=2. The base b=1 causes no division problem.

If M is even, h_p=1 for every retained vertex (p=1 mod4). Therefore the factor 2^(h_p-1) disappears exactly and
    M | (5^w_p U_p-1) whenever 5^w_p U_p>1.              (3)
In particular the modulus can be recovered as a divisor of one local weighted boundary product minus one. There is no condition requiring all roots to be charged, all rows unary, or all children retained.

If a row has w_p=0 and is modal unary p=2s-1, its exit cannot occur for an odd modulus d|M when p=1 mod d: invert 2 modulo d to get s=1 mod d. Hence for root-connected cuts modulo odd d (equivalently 2d for odd labels), pure modal unary rows do not contribute a boundary. The corresponding row congruence uses d instead of M. For the full even modulus an exit may occur because of loss of one dyadic valuation; no preservation of the full modulus is claimed.

## 3. Additional constraints at individual rows
For even M, a charged row without boundary (U_p=1,w_p>0) has M|(5^w_p-1). Consequently q=5 is impossible for such a row, ord_M(5)|w_p if 5 is coprime to M, and for t>=2
    2^(t-2)|w_p, so b<=4w_p.
Indeed v2(5^w-1)=2+v2(w) for positive integer w, by factoring the odd multiple and then repeated squaring. Thus a single such row controls the entire dyadic base, rather than total packet charge. When 5|M, (1) prohibits w_p>0 even at a boundary row; every nontrivial row has U_p>1 and M|(U_p-1). In particular a nonempty even-M cut with 5|M must have a boundary and cannot be a complete forest. This is uniform in j.

For odd M, a boundary-free, charge-free nonmodal row h_p>1 satisfies M|(2^(h_p-1)-1), so ord_M(2)|h_p-1. More generally (1) is a mixed smooth relation at every boundary-free row, not only at root leaves.

A packet is 3-clean if all labels of its complete ordinary forest are 1 mod3. All packets are 3-clean except at most one, because 3 has a unique supplier: a label 2 mod3 necessarily supplies 3; if that supplier is ordinary, it and 3 lie in the same tree. If 3 is absent then every ordinary label is 1 mod3. For a 3-clean packet, reducing the displayed formula for B_p modulo3 shows B_p=1 mod3 too; hence
    lcm(3,M) | g(Q).
When a is odd the binary base owns 3 directly, so every binary nonbase packet is clean; 3 cannot divide a (otherwise 9 divides 2^a+1). When t>=2 on the binary side, 2^b+1 is 5-free and 2 mod3, so an ordinary base root must be 2 mod3 and supplies 3. Thus every binary nonbase packet is again clean. For even a with t=1, at most one selected nonbase packet is unclean. Analogous direct-3 statements hold when e is odd on the five side. These factors of 3 are not counted twice when q=3.

## 4. Aggregate bounds for both sources
Let Q_i,i=0,...,r be the base and highest prime-power selections, g_i=g(Q_i), M_i=b*d_i for i>0 and M0=b. Since lcm(M0,...,Mr)=E, and prod M_i=b^r E,
    E | lcm(g_0,...,g_r),   b^r E | prod g_i.            (4)
The exceptional empty base is interpreted as above. This also works for u=1.

For each nonempty cut choose any one row with B_p>1 and call its value B_i. The gcd can always be replaced by B_i-1 in (4); for the empty base put B_0=5. If s is the number of 3-clean selected NONBASE packets with q!=3, then
    3^s b^r E | prod (B_i-1).                           (5)
In particular s=r for odd E (the corresponding base directly supplies 3 and 3 cannot divide E); s>=max(0,r-1) for binary t>=2, and s>=max(0,r-2) for binary t=1. For the odd-source odd exponent, 9 divides 5^e+1 if 3|e, again forbidden. The selected rows and all their ordinary boundary primes are disjoint across packets.

If E is even, all B_i=5^(w_i) U_i, except the empty base value 5. Let A_* be the product over all packets of 5^(W_G+c) U where U is the product of all immediate boundary labels, W_G=sum w, c=v5(Q). This agrees with previous report on the binary side, and makes sense on the five side (c=0). Row factors divide their packet A_i: boundary labels have unique supply, and row charge is a summand. The empty base A0=5. Thus (5) implies the stronger linear estimate
    3^s b^r E <= prod (B_i-1) < A_*                    (6)
for all even E, including b=2,u=1. This eliminates the previous ninth power and its large constant. It needs no prior pure-quotient classification or transcendence theorem. It also allows replacing A_* by the much smaller product of chosen row factors. For odd E the same argument after including 2^(h_i-1) gives
    3^r E <= prod (B_i-1) < 2^J A_*,  J=sum_{selected rows}(h_i-1).
This dyadic correction is not bounded a priori. The lcm or gcd forms can be substantially sharper than product bounds.

## 5. Remaining obstruction
The variable row values are not bounded absolutely. In particular U_p can contain a very large boundary label, and the divisibility M|(B_p-1) alone does not bound that label or its prime factors. For even E the task reduces to controlling selected weighted boundary factors, not bounding the total forest size. It would be invalid to infer absolute boundedness from the linear dependence on A_*. The modular gcd, local charge-only constraints and clean-packet improvement are the new deductions in this report. We do not claim historical priority or that the full conjecture is settled.

Sources: preceding proof https://github.com/miracleyacchi-lab/open-math-research/tree/ba7001119fe5afdfa2ae5c4b0961832fe63aa603/Erdos1052/Reports/congruence-frontier-bound-20261215 ; related root-leaf congruences https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/prime-index-root-mass-20261215/PROOF.md (blob 8bfb623d91e6415d191476aeb49324fb83d66bd6, read); official target https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 .

## 6. Verification
check.py ran twice with identical results. It tested 46 distinct binary/five source packet candidates, 13 locally admissible complete source forests (9 even M, 5 clean), 15 retained row congruences, and six aggregate source selections at known UPN exponent pairs. A second block tested 386 admissible single ordinary trees up to root label 10000, with 3451 arbitrary-modulus cuts, 4539 retained rows, 3289 boundary exits, and 30 even-M charged rows without exits. The latter trees are source-blind arithmetic controls, not new UPNs or assigned source packets. These finite replays check the exact row algebra; the universal proof is Sections 1-4. SHA256SUMS binds the report, checker and log.
