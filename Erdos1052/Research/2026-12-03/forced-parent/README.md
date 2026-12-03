# Erdős 1052 — forced first parent and transfer-only multiplicity bounds

2026-12-03 JST. M = mathematical proof, C = executed exact arithmetic regression, P = uncompiled elementary Lean candidate, O = open. Original H2 is NOT solved. No GitHub operations. Pinned target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, saved definition b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. The previous local `erdos1052_fermat_order_20261203` RUN.sh was replayed: ALL_FERMAT_ORDER_CONTROLS_REPRODUCED. The preceding binary_packet and cyclotomic_parity reports were inspected. Their results are inputs, not new counts. Concurrent/literature-wide novelty is unverified. This note removes dependence on BOTH t and q from the prior prime-power multiplicity bound; it does not bound the magnitudes of t or q themselves.

## 1. Exact setting

Assume a,e>0 and a finite set P of distinct primes excluding 2 and 5 with

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.        (E)

Ordinary primes have unique supply with multiplicity one. Edges p -> ordinary prime factors of p+1 strictly descend. The complete binary and five forests D2,D5 partition P. Put F(S)=prod_(p in S)(1+1/p); F(P)<2. Write a=b*u, b=2^t, t=v2(a), u odd. Put X=v5(2^a+1)+sum_D2 v5(p+1), so X<=e. Factor

    2^a+1=prod_(v|u) C_v, C_v=Phi_(2v)(2^b).

Each C_v supplies a complete ordinary descendant forest S_v. The forests are disjoint even if the factors share a power of 5 (ordinary primes cannot overlap). For H_v=sum_S_v v2(p+1), T_v=v5(C_v)+sum_S_v v5(p+1), cancellation gives

    F(S_v)=2^H_v 5^T_v/C_v, sum_(v|u) T_v=X.

A pure packet means T_v=0. For v=q^(j+1), with q odd prime, d=b*q^j, the packet integer is Q(d,q)=(2^(dq)+1)/(2^d+1). Put x=2^-d. Pure Q has H=d(q-1) and F=(1+x)/(1+x^q), as 2^(d(q-1)-1)<Q<2^(d(q-1)) and 1<F<2. All these identities are previous inputs.

## 2. Odd-parity cyclotomic normalization (prior input, restated)

For general v>1, let s=v/rad(v), k=omega(v), d=b*s, x=2^-d, N=b*phi(v). By the Moebius product formula,

    C_v / 2^N = prod_(J subset I) (1+x^(prod_(q in J)q))^((-1)^(k-|J|)), I={q:q|v}.

With A the product over odd subsets and B the product over positive even subsets, set W=(1+x) B/A. Then C_v/2^N=W when k is even and 1/W when k is odd. For x<=1/2,

    1+x-x^3/(1-x) <= W < 1+x, W>1.                         (1)

Indeed A/B>1: if p=min I, B<=1/(1-x^(3p)/(1-x^2))<1+x^p<=A, using distinct odd subset products and prod(1-z_i)>=1-sum z_i. Also A<=1/(1-x^3/(1-x^2)), B>=1. These prove (1); strict W>1 follows from x^2/(1-x)<=1/2. Pure odd k gives H=N, F=W. Pure even k gives H=N+1, F=2/W. For d>=8, for either parity, 256/257 <= C_v/2^N <=257/256, with strict endpoints unnecessary here.

## 3. M1: forced first parent for every pure odd-parity packet

Assume d>=6 and F(S) is the pure odd-parity product W (in particular any Q(d,q)). From (1) all vertices p>2^d. A terminal leaf ell=2^h-1 has h prime and h>=d+1. Every upward path from a leaf l satisfies p_i>=1+2^i(l-1). Its factor product is at most (l+1)/(l-1), by telescoping. Every vertex lies on some leaf path, and counting overlaps only increases the product. If h=d+1 is absent, all leaf exponents are distinct odd integers >=d+2, so their path products are bounded by 1/(1-(2/3)x). This is strictly below 1+x-x^3/(1-x) (already for d>=2), contradiction. Thus ell=2^(d+1)-1 is a leaf, and d+1 is prime, so d even. This is the earlier forced-leaf lemma.

NEW: its immediate parent must exist and equal p=2*ell-1=2^(d+2)-3. Suppose not. If no parent, the ell path has just its own factor. If a parent exists, purity gives p+1=2^h*product(children). If ell is its sole child, h>=1. Since ell=1 mod 3, any even h would make p=0 mod 3, impossible for p>ell>3. If h=1 the desired parent exists; otherwise h>=3 and p>=8*ell-1. If there is another child r, r>2^d>=64 and p+1>=2*ell*r>=8*ell, giving the same bound. Therefore in either absence or failure of the desired parent, the contribution of the ell path is at most

    ((ell+1)/ell) * (8*ell)/(8*ell-2) = 1/(1-5*x/8).

All other leaves have distinct odd exponent >=d+3, and their total 2^(1-h) is at most x/3. Their path products are at most 1/(1-x/3). Thus

    F(S) <= U=1/((1-x/3)*(1-5*x/8)).

For 0<x<=1/64, (1) gives F(S)>=1+(63/64)x, since x^2/(1-x)<=1/4032<1/64. But

    U-1 <= (23/24)x/(1-23/1536) = (1472/1513)x < (63/64)x.

Contradiction. So BOTH ell and its actual parent 2*ell-1 are forced prime vertices. This is not the previous single-leaf assumption: arbitrary branching and arbitrary numbers of leaves were allowed. The proof uses only exact inequalities and the unique-parent forest.

Consequences: a pure odd-parity packet with d>=6 cannot have d=2 mod3, or d=4 mod5, since d+1 would be composite. If d=1 mod5, d is even, so d=6 mod10. The forced parent 2^(d+2)-3 is divisible by 11 because 2^10=1 and 2^8=3 mod11, and it exceeds 11. Thus it cannot be pure either. In particular every such packet with d mod5 in {1,4} is charged.

## 4. M2: uniform count of charged prime-power packets

Assume t>=3, b>=8. For each q|u let m=v_q(u)>=1; consider the disjoint prime-power packets indexed by j=0,...,m-1, d=b*q^j. Let B_q count charged (T>0) packets. We show m<=2 B_q uniformly in t and q.

* t odd, q!=3: every even j has d=2 mod3, hence charged.
* t even, q!=5: every even j has d mod5 in {1,4}, because 2^t and q^j are nonzero squares modulo 5. By M1 it is charged. This includes q=3.
* t even, q=5: every odd j has d=2 mod3; j=0 is also charged since d mod5 in {1,4}. The indicated count is at least ceil(m/2).
* t odd, q=3: ALL packets are charged (prior q=3 lemma, direct reproof). Pure Q would have H=2d and every leaf charge >=d+1; hence exactly one leaf ell and a unary chain. Its root must be Q=2^(2d)-2^d+1. With total unary exponent J=d-1, it equals ell*2^J-A where A is a sum of distinct powers of 2 at positions <J. Substitution gives A=2^J-1, forcing all J consecutive multipliers equal to 2. The labels are p_i=1+2^i(ell-1), i=0,...,d-1. Here d=b*3^j is divisible by 8 and not 5. If d=8 then ell=511 composite. Otherwise d>=16, ord_11(2)=10 and ell-1=2*(2^d-1) is nonzero mod11. Some i=0,...,9 gives 11|p_i, with p_i>11, contradiction.

The prime-power families for different q use distinct cyclotomic factors, so writing B for the TOTAL number of charged nonbase packets over all v|u, v>1, gives

    Omega(u) <= 2 sum_q B_q <= 2 B.                         (2)

Also every squarefree nontrivial v is charged: d=b; even k cannot be pure since F>2/(1+x) and a separate 3 in the base (see §5). For odd k, t odd gives d=2 mod3; t even gives d mod5 in {1,4}. Unlike the previous Fermat-order bound, (2) has no factor depending on v2(t), t, or q.

## 5. M3: charge weights and the base (original H2 high-dyadic branch)

Assume additionally 8 does not divide e (as in original H2). C_1=2^b+1 is 5-free and 2 mod3; an ordinary root 2 mod3 supplies 3 in S_1. Thus e even, and F(S_1)>=4/3. The five forest contains 13->7 for e=2 mod4 (abundance 16/13), or 313->157->79 for e=4 mod8 (abundance 320/313). These follow from 26|5^e+1 or 626|5^e+1. If T_1=0, F(S_1)=2/(1+2^-b) and F(S_1)*F(D5)>2 since 320/313>1+2^-b. If T_1=1, F(S_1)=2^(H_1-b)*5/(1+2^-b); H_1<=b-2 gives <5/4, H_1>=b-1 gives >2. Both impossible. Thus T_1>=2 (previous elementary base theorem).

For any nonbase packet, 3 absent, so F(S_v)<3/2. In particular even-parity purity is impossible since 2/W>=512/257>3/2. For T=1,2,3, from the normalization C_v/2^N in [256/257,257/256], the unique admissible H-N is respectively -2,-4,-6: the corresponding numbers 5/4,25/16,125/64 times a factor in [256/257,257/256] lie in (1,2), and changing H by 1 leaves (1,2) (these comparisons are exact). Since 400/257>3/2 and 500/257>3/2, T=2 and T=3 are impossible.

If T=1 and 7 absent, all pure leaves have exponents odd >=5, because 3 and 7 absent. Their combined leaf-path envelope is at most 12/11, from the geometric sum 1/12. At most one leaf has positive 5-charge; if present, it is 2^h*5-1>=19 (h=1 gives composite 9), so its path envelope is at most 10/9. If no mixed leaf exists, omit that factor. Thus F(S_v)<=40/33. But T=1 implies F(S_v)>=320/257>40/33. Contradiction. Therefore every T=1 nonbase packet contains 7. At most one such packet exists, by disjointness; none exists when e=2 mod4, as 7 is in D5.

All charged nonbase packets therefore have charge >=4 except at most one with charge 1. Let E be their number with T=1 (E<=1, E=0 if e=2 mod4). From the exact total,

    X >= T_1 + 4 B - 3 E >= 2 + 4 B - 3 E.

Put K=floor((X+1)/4), or K=floor((X-2)/4) when e=2 mod4. Then B<=K, and by (2)

    Omega(u) <= 2 K.                                        (3)

This includes u=q^m, hence m<=2K for every t>=3 and arbitrary odd prime q. It is strictly stronger than the initially obtained 2(X-2) bound. In particular if e=2 mod4 and u>1 then X>=6 (one charged first-layer packet of charge >=4). If X=T_1 then u=1, for either parity. For m=1 itself, a nonbase packet is mandatory and is either charge 1 containing 7 or charge >=4; charge 1 is impossible for e=2 mod4. No bound on q's magnitude is inferred from this.

## 6. M4: improved all-divisor count for many distinct factors

For u>1 write u=prod_i q_i^m_i, r=omega(u), tau=prod_i(m_i+1), Pm=prod_i m_i. Let Codd=Pm-indicator(r even)*prod_i(m_i-1) be the number of cores s=v/rad(v) supporting at least one odd-parity packet. To prove this count, each exponent j_i of s lies in [0,m_i-1]; if j_i>0 the radical must include q_i, otherwise it may be included or omitted. An odd nonempty radical is possible except when all j_i>0 and r even. For each core at most one odd-parity packet can be pure because they would share the forced Mersenne leaf. All even-parity packets are charged, and core s=1 is charged by M1/M2. Therefore B>=tau-Codd (nonbase count tau-1 minus at most Codd-1 pure ones). Combining with M3 gives

    tau(u)-Codd <= K.                                       (4)

For r>=2, tau-Pm contains 1 and all m_i and is at least 2^r-1, so

    Omega(u) <= K-1, 2^r <= K+1.

For r=2, tau-Codd=m1*m2+2, so m1*m2<=K-2. For r>=2, letting D=tau-Pm, D-1>=Pm/m1+Pm/m2>=2sqrt(Pm); thus tau=Pm+D<=(D+1)^2/4<=(K+1)^2/4. These are conditional consequences of the same exact E, not a new assumption on the odd part.

An optional strengthening for all-divisor count: every square core s with gcd(s,3)=1 for odd t, or gcd(s,5)=1 for even t, is forbidden to be pure by M1. Let A_i=ceil(m_i/2), replacing A_i by 1 for q_i=3 in the odd-t case or q_i=5 in the even-t case. There are Ecore=prod A_i-indicator(r even)*prod(A_i-1) such cores with an odd radical available (choose even exponents of s; forced zero at the exceptional index). Thus B>=tau-1-Codd+Ecore, and tau-1-Codd+Ecore<=K. This is not used for (3).

## 7. Scope, consequences, and limitations

For original H2 the remaining low t are 0,1. For t=0, previous forced-leaf lemma rules out every pure Q after j=0 (odd d>=3); at most one first packet is pure since 7 is forced in each pure first packet disjoint from the base 3. Hence Omega(u)<=X+1<=2X. For t=1 the base consumes 1 (C_1=5); every positive even j for q!=3 is charged since 2*q^j+1 is a proper multiple of 3. For q=3 every j>=1 is charged (one-leaf proof above, with d=6 forcing 253 composite, d>=18 using 11). At most one first-layer pure packet (forced 7). Thus Omega(u)<=2*(X-1)+2=2X. All original H2 therefore satisfy Omega(u)<=2X<=2e; the high-dyadic estimate (3) is much stronger. The low-t results are elementary corollaries using the prior forced-leaf results, not counted as new high-dyadic estimates.

In particular, for X bounded and largest odd prime factor at most L, u<=L^(2K) in high dyadic H2, independent of t; u=1 needs no largest-prime convention. A hypothetical divergent-a family with bounded X can no longer have unbounded odd-factor multiplicity, even when both t and q grow. But it can still have t->infinity or unbounded largest odd prime factor, and X may itself diverge. We have NOT ruled out m=1 with large q and adequate charge, nor bounded a uniformly. This is a global count/charge theorem, not another cutoff or a density argument. No counterexample is constructed.

## 8. Verification and references

`audit.py` and `verify.py` check the exact rational inequalities, cyclotomic normalization, modular cases, charge weights, and divisor-core counts using standard-library integers/Fraction. The finite regression checks do NOT prove the universal forest lemma; the paper proof in §§3–6 does. `ForcedParentArithmetic.lean` is a standalone elementary arithmetic candidate with no intended `sorry` or extra axioms; it is NOT a formalization of the forest construction or H2. Lean/lake unavailable in authoring runtime, no kernel acceptance or axiom audit claimed. `RUN.sh` reruns audits and compares JSON, validates SHA256, and optionally compiles in a supplied existing Mathlib project. No remote ledger update or official submission.

Prior inputs: binary_packet, cyclotomic_parity, fermat_order reports in the preceding chat artifacts; previous source identities and unique supply. External mathematical input is only elementary cyclotomic factorization, basic prime factorization, and the path telescope (proved here). Original target: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 . Original problem: https://www.erdosproblems.com/1052 .
