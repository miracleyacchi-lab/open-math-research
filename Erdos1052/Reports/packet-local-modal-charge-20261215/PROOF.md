# Packet-local sparse denominator and charge bounds (2026-12-15 JST)

Paper-level partial theorem; no H2/R2 closure, uniform a/L/K/R bound, Lean verification or official submission. Full proof and exact check.py supplied in the conversation archive. Credits: modal-compression-polynomial-20261215, binary-span-polynomial-20261215, source-local-sunit-fermat-20261214, local-charge-dominant-antichain-20261215, rare-multiplier-dispersion-20261214. Targeted review, no worldwide novelty claim.

## 1. Setup

Assume (2^a+1)(5^e+1)prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p, ordinary P distinct odd primes outside 5. Unique multiplicity-one supply gives disjoint complete ordinary forests. Put b=2^v2(a), u=a/b odd. Every packet Q=Phi_{2d}(2^b), d|u, has complete ordinary root subforest and Q=5^c R. Its local charge X_Q=c+sum_{p in forest}v5(p+1). Forest abundance F<2.

Choose r positive odd heights h and compress constant pure unary stretches of length ell by the exact map x -> 2^(ell*h)x+(1-2^(ell*h))/(2^h-1). Compressed forest L leaves, M nodes. Its expansion has N<=prod_{i=1..L}(1+2M_i)<=(1+2M/L)^L terms by leaf-starting path cover and weighted cut antichains (at most two constant choices at a cut). For empty forest N=1. With d0=Lr and B=prod_h(2^h-1)^L, clear denominators and expand unused binomials. Thus BQ=sum_i z_i, n<=2^d0 N indexed signed integer {2,5}-unit terms z_i, each odd part <=5^X_Q. Charge-degree groups agree with the original uncompressed expansion because only pure unary stretches were compressed. Write B=prod_{l=1..d0}(2^t_l-1), E=sum t_l. Every prime divisor of B has odd order of 2; hence gcd(B,2^s+1)=1 for all s>=1.

## 2. Elementary paired sparse-denominator lemma

Let P(T) be monic integral of degree D>=1, T0=||P||_1, m,u>=1, A=P(2^m)>1, gcd(A,2B)=1. Assume Q=P(2^(mu))/A is a positive integer, BQ=sum_{i=1..n} z_i. For nonzero integer z define w(z)=floor(log2 oddpart(|z|))+popcount(oddpart(|z|)). Then
 G=n*m*D+T0*(sum_i w(z_i)+2^d0),
 m*u<=2^d0 G.                                         (1)

Proof. The earlier binary-span lemma: a minimal indexed integer zero sum has exponent span <=sum w(z)-2. For signed dyadic powers merge two same-sign minimal-exponent terms and induct; for general integers expand odd parts into binary tokens, partition into minimal dyadic zero blocks and join tokens from each original term and each block. The incidence graph is connected by minimality; its exponent intervals have total length <=sum w-2.

Expand A sum_i z_i - B P(2^(mu))=0, replacing each coefficient c by |c| signed copies of its dyadic monomial. Each z_i gives T0 terms shifted by m*k, 0<=k<=D, whose sum is A z_i. Partition the equation into minimal zero blocks and connect terms both within blocks and within these T0-term groups. Every connected component sums to zero and contains complete groups. Its v2 diameter is <=G by a simple path in the incidence graph (each group has diameter <=mD; total block diameters <=T0*(sum_i w(z_i)+2^d0)).

Sort t_l. Starting S=0 include next t_l while t_l<=S+G, then stop. With k included, S<=(2^k-1)G; omitted heights >S+G. In B's subset expansion the terms whose subtracted heights are only included lie in [E-S,E], with sum 2^(E-S)prod_included(2^t_l-1); every other term lies strictly below E-S-G. If m*u>2^d0 G, take the top target terms arising from the monic leading term of P(2^(mu)) times this top part of B. Their exponents are in [m*u*D+E-S,m*u*D+E]. Every other target term lies >G below (either omitted height or lower polynomial degree). Therefore the union of graph components containing top target terms contains no other target terms. Its forest-group sum is divisible by A but its target sum is -2^(m*u*D+E-S)prod_included(2^t_l-1), coprime to A. Contradiction. This proves (1).

For H=bitlength(5^X_Q), w(z_i)<=2H-1, yielding
 u <= 2^(2d0)[D N+(T0/m)((2H-1)N+1)].              (2)
Coprimality is essential (negative control B=3=2^2-1, P=T+1,m=1,u=101,z=(2^101,1), G=10).

## 3. Charge rigidity before any exponent-ratio bound

For k let C5(k) be a finite nondecreasing bound on the 5-valuation differences within minimal vanishing sums of at most k signed rational {2,5}-units. This exists by ESS (normalize by one term, apply theorem to finite-rank product group). We do not claim a numeric height bound.

The expanded equation in section 2 has at most K=T0*2^d0*(N+1) terms, independent of u,m, chosen heights. Claim
 X_Q <= N C5(K).                                    (3)

For original subtree T_v define D_v=prod_{p in T_v}2^h_p5^w_p=p_v F(T_v)>=p_v+1, and A_T=prod_{p in T}2^h_p5^w_p. Uncompressed antichain I term is (-1)^|I| A_T/prod_{v in I}D_v, leading term A_T. Since Z=sum_v 1/D_v<ln 2, total negative magnitude <=A_T sinh Z<3A_T/4. Every upper slice of 5-degree contains the leading term and is positive (empty forest trivial). Multiplying by 5^c preserves positivity; pure compression preserves each charge-degree sum. Clearing B and multiplying by A with signed dyadic expansions multiply the grouped sums by positive B*A, without introducing new 5-degrees. Target terms have degree zero. List degrees 0=d_0<...<d_l=X_Q, l<=N. If a gap exceeds C5(K), every minimal zero block is on one side; the upper slice is then zero, contradiction. This proves (3) without a prior bound on exponent ratio or charge, allowing moving modal heights and arbitrary run lengths.

## 4. Applications

For d=v*q^j, q odd prime not dividing v, set m=b*q^(j-1), P(T)=Phi_{2v}(T), D=phi(v), T0=||P||_1. Cyclotomic identity gives Q=P(2^(m*q))/P(2^m). A divides 2^(mv)+1 and is >1, so coprimality holds. Equations (2),(3) bound q and X_Q from fixed v,L,M,r alone, independently of b,j,other packets,e,chosen height sizes. For prime-power packets v=1:
 q<=2^(2d0)[N+(2/m)((2H-1)N+1)].
If m>=4H, q<=3*2^(2d0)N.

Use the prior mod5 modal automaton: mark leaves, branches, labels not 1 mod3 (at most 2 globally); <=2L+2 marks. Choose one pure odd representative height per class 1,3 mod4 per remaining unary block. Mark R_Q other rows, including charged ones. The allowed transitions after first row on residues {1,2,3} are h=1 mod4:1->1,2->3; h=3 mod4:1->2,3->3. At most five constant runs per remaining segment. Consequently r<=4L+4, M<=6(2L+R_Q+2). For fixed L<=L0,X_Q<=X0, H0=bitlength(5^X0), C0=(4H0+1)*2^(8L0(L0+1)), every prime-power packet satisfies
 q<=C0(12R_Q+24L0+25)^L0.
Each is nonempty because v5(Q)<=1 by LTE and Q>5 when q=5. The lower bounds on R_Q can be summed over disjoint prime-power layers. Even if X unbounded, fixed local L and R_Q imply bounded q via (3). No uniform bound on L or R_Q proved; unrestricted fixed-e finiteness and official H2 remain open.

## 5. Actual verification

Local check.py ran twice, cmp identical:
{"actual_group_equations":111,"compressed_charge_profiles":500,"coprimality_negative_control":1,"cyclotomic_identities":108,"known_full_binary_forests":3,"known_prime_power_packets":3,"positive_charge_slices":2713,"separated_top_clusters":1400,"zero_components":34635}
PASS. SHA256 check.py 4ead8cbb8f3d7a553b8009350ea8235d0960d51a0a957047909528dde2b2fa2d; check.log f12f43f7a156adc236a5f93f0e1e2b9a9f3e3e60a2d2711bd568c4bd6370d094. Signed binary carrying algorithm constructs zero components, not necessarily minimal. Tests are arithmetic controls, not proof by finite examples or verification of ESS. Known balances outside H2. Full local proof SHA256 63ee80867d24ec573f657bda9cd0f5790ba15d5877e4e4aba7f33b82a00ca9c3.

Sources: official H2 and R2 children https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 (open, checked 2026-12-15). ESS Annals of Mathematics 155 (2002), 807-836, DOI 10.2307/3062133, https://annals.math.princeton.edu/2002/155-3/p04. Classical Graham and Subbarao-Warren. Corrected Maciejewski certxiv:2611.00005 does not supply a 3-Higgs theorem; no reliance on it. No comprehensive archive/nonpublic audit or absolute upper bound.
