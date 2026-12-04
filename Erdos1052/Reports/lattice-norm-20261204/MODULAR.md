# Modular multiplier compression, including unbounded transfer

## 1. Uniform cardinality bound from one congruence

Use the exact ordinary forest of (E) as in PROOF.md, or either complete source forest S. Here h=v2(p+1), t=v5(p+1), m_p=2^h 5^t, independently of the source base. Let q be any odd prime, fixed or varying. Write K=K_q(S)=#{p in S : m_p != 1 mod q}, N=|S|. Then

    N <= 2 q (K+1).                                                     (M1)

If q is absent from S, the stronger N<=2qK holds. No bound on the number of different h,t values, magnitude of h,t, or mixed-vertex count is assumed.

Proof. Call a vertex regular unary if m_p=1 mod q and it has exactly one ordinary child. An unmarked leaf (m_p=1 mod q) has p=m_p-1 divisible by q, hence p=q. At most one such leaf exists. Thus L<=K+1, or L<=K if q absent. Write r for the number of roots. The sum over vertices of their child counts is N-r, hence the sum of (child count-1) over branching vertices equals L-r; in particular branching vertices number at most L-r. Mark every nonregular-unary vertex as an event. E<=K+1+L-r<=2K+2-r; if q absent, E<=K+L-r<=2K-r. (The empty forest is immediate.) Following children down a regular-unary chain ends at an event. Distinct maximal regular-unary chains have distinct bottom events by unique supply, so at most E chains occur. Read consecutive regular labels upward: p_next=m_next p_prev-1 = p_prev-1 mod q. Any q consecutive labels contain a multiple of q; by primality it must equal q. A chain not containing q has at most q-1 labels, and a chain containing q at most 2q-1 labels. At most one chain contains q. Therefore N<=E+(q-1)E+q=q(E+1)<=2q(K+1), since nonempty forest r>=1. If q absent, N<=qE<=2qK. All bounds are valid for arbitrary forest size.

This generalizes the case of pure dyadic charges divisible by a fixed d>=2: take any odd prime q dividing 2^d-1, so 2^h=1 mod q whenever d|h. Unlike a bounded alphabet of h values, this permits infinitely many allowed h. It also allows mixed multipliers of arbitrary height if 2^h5^t=1 mod q, so it is not restricted to bounded X.

## 2. Effective exponent cap from a finite number of ordinary vertices

Let s=|P|+2 count the prime-power components of the actual integer U=2^a5^e prod P. Unitariy perfect balance means product_i(1+1/b_i)=2 for the sorted integer prime powers 2<=b_1<=...<=b_s. Let F_j=product_{i<=j}(1+1/b_i), B_j=product_{i<=j}b_i, F_0=B_0=1. For j<s, F_j<2 and 2-F_j>=1/B_j by rational separation. For each i<=s,

    1/B_(i-1) <= 2-F_(i-1) = sum_{j=i}^s F_(j-1)/b_j <= 2s/b_i.

Thus b_i<=2s B_(i-1), B_i<=2s B_(i-1)^2, and induction gives b_i<=(2s)^(2^(i-1)). In particular

    max(a,e) < 2^(s-1) ell_2(2s).                                       (M2)

For any upper bound s<=s0, the RHS with s0 is also valid by monotonicity. This proof is elementary; no assumption on heights or S-unit theorem needed. It is a standard rational-gap finiteness argument, not claimed new in isolation.

Combining (M1) and (M2): for any fixed q and K0, all exact balances with K_q(P)<=K0 have a computable common bound on both exponents, s0=2q(K0+1)+2. This holds whether X is bounded or unbounded. More generally distinct fixed q2,q5 and bounded K_q2(D2),K_q5(D5) suffice by summing their cardinality bounds.

For the bounded-X branch it suffices to impose the modular condition on the binary forest alone. From exact E, X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h, and 2^Y<5^X<2^(Y+1) as each normalized source abundance lies strictly between 1 and 2. Hence |D5|<=Y<3X. If X<=X0 and K_q(D2)<=K0, use s0=2q(K0+1)+3X0+2 in (M2). This also covers a fixed d>=2 dividing all but finitely many pure binary h, with bounded X: mixed count <=X0 and nondivisible pure count <=D0 imply K_q(D2)<=X0+D0 for any fixed q|2^d-1. No cap on the size or number of allowed distinct h is needed.

An unbounded-a sequence must therefore have K_q(P) unbounded for EVERY fixed odd prime q. If X is bounded, K_q(D2) must be unbounded for every fixed q. In particular, the new criterion rules out common fixed-divisor pure-multiplier alphabets with bounded errors. Combined with PROOF.md, a common step of all but bounded-residual pure exponents cannot be both much larger than log n and have low residual; nor can it retain a fixed divisor with bounded exceptions in the bounded-X branch. There is still no proof that an arbitrary escaping sequence admits either of these favorable structures. Neither M1 nor M2 bounds a unconditionally: K_q may grow for every q. If X is unbounded and only one source has bounded K, the other may still grow; we do not infer a cap in that case.

## 3. Checks

modular_audit.py independently checks the modular run bound by complete finite residue enumeration (not finite prime enumeration), path partition counting for random prime-free forest shapes satisfying the necessary leaf/count conditions, and exact rational peeling on the actual known FiveSupport balances 60, 87360, 146361946186458562560000. It also searches for relaxed counterexamples when distinctness is dropped: repeating the same divisible residue at more than one position is allowed then. These are finite regression controls, not the proof. The Lean candidate contains extracted arithmetic inequalities, not the complete modular forest theorem.
