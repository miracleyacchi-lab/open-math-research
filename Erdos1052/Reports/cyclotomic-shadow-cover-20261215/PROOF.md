# Cyclotomic shadow coverage and forced height deficit
2026-12-15 JST. Continuation of quotient-residual-lattice. New exact cyclotomic coverage and order matching restrictions; fixed-deficit low-residual class bounded with NO additional bound on index reduction N/L. Unrestricted absolute transfer bound remains open.

## 1. Definitions and inputs
Actual single-five odd-a H2: a odd, e=4 mod8, X>=33, Y=floor(log_2(5^X)), e<2^Y. Ordinary supply is unique; after removing fixed 3 and 313->157->79, remaining roots and rows have distinct ordinary prime labels p>=7. Row p_v+1=m_v prod(child p), m_v=2^h_v 5^w_v, h_v>=1, w_v>=0. Full remaining binary source Q=(2^a+1)/3 has sum w=X; full remaining five source Q=(5^e+1)/626 has sum h=H=Y-6 and sum w=W=e-X-1.

More generally take any actual complete quotient forest Q=(b^N+1)/A, A=b^n+1, N/n odd >=3, b=2 with n,N odd or b=5 with n,N=4 mod8. A and Q coprime under actual ordinary supply; Q squarefree, all its factors ordinary. Write n0=1 for binary, 4 for five and u=N/n0 odd. A signed cut is a nonempty antichain of vertices with assigned t_v=+/-1, discarding descendants and reevaluating visible rows, producing shadow root values z_r and product Z. D=prod m_v=QF with F<2, D_v=subtree mass, G=prod D_v/L(t_v), L(+1)=1,L(-1)=2. Let d=min_v [v_b(p_v-t_v)+ancestor b-charge], s=min_v [v_c(p_v-t_v)+ancestor c-charge], c=other base. Prior residual lattice gives b^d c^s | Q-Z and U=(AZ-1)/b^d integer nonzero with b^d G |U|<=AD and |U|<b^(N-d). Set T=A-b^(n-1). If 0<U<T, then U=b^j with 0<=j<n and kappa=d+j an odd multiple of n, n<=kappa<N, Z=(b^kappa+1)/A. Negative small residual is impossible on five, and also binary if s>=1: otherwise U=-2^j, kappa even multiple of n, so A(Q-Z)=2^N+2^kappa not divisible by 5 because N-kappa odd. These statements use the prior lattice; they do not assert low residual must occur.

## 2. Exact gcd and cyclotomic coverage
Assume positive small residual. Put g=gcd(N,kappa), v=g/n0. Then n|g, v is a proper divisor of u. Since N/g and kappa/g are odd and coprime, gcd(b^N+1,b^kappa+1)=b^g+1. Proof: write B=b^g, M=N/g,K=kappa/g. For any common divisor D0, B invertible mod D0; choose integers i,j with iM+jK=1. Then i+j odd and B==(-1)^(i+j)==-1 mod D0; conversely B+1 divides both. Divide out common A:
    gcd(Q,Z)=Q_g=(b^g+1)/A.                            (1)
Every ordinary prime of Q/Q_g must belong to a touched true-root tree (one containing at least one mark), since untouched roots divide Z. Denote number of touched roots R and number of distinct prime factors of Q/Q_g by M0. Then R>=M0.

Let B=b^n0. The standard cyclotomic identity gives (B^u+1)/(B^v+1)=prod_{l|u, l not|v} Phi_{2l}(B). Each factor is integer >1: primitive 2l-th roots zeta are never 1, hence |B-zeta|>1. Since the product Q/Q_g is squarefree, each factor contributes at least one different prime, all ordinary. Thus
    R >= M0 >= tau(u)-tau(v).                          (2)
For any q^alpha||u, beta=v_q(v)<alpha, all divisors with q-exponent>beta are absent, giving
    R >= (alpha-beta) prod_{p!=q, p^gamma||u}(gamma+1)
      >= 2^(omega(u)-1).                               (3)
Also tau(u)-tau(v)>=Omega(u/v) by a divisor chain increasing one exponent at each step.

In particular R=1 forces tau(u)-tau(v)=1. Hence u=q^alpha and v=q^(alpha-1) for an odd prime q; otherwise (3) gives at least 2 absent divisors, or alpha-beta>=2. In this case
    N=n0 q^alpha, g=N/q,
    p=(b^N+1)/(b^(N/q)+1) is PRIME,                    (4)
because Q/Q_g is squarefree with exactly one prime factor. This p is the unique touched actual root; untouched root product is Q_g. Its shadow root is z=(b^kappa+1)/(b^g+1)>0, with kappa=lambda g, lambda odd, 1<=lambda<=q-2. No assumption that kappa divides N. In every cut touching fewer than 2^(omega(u)-1) roots, |U|>=T (five always, binary with s>=1). Consequently b^d G <= (A/T)D; five has A/T<5/4. In the positive eps+ centered residue case on five with s>=2, prior residue lattice gives U>=4A+1, so 5^d G<D/4.

## 3. Height and charge density
In full five source, each true root p is 1 mod8 and h_root=1. For an all-minus cut with s>=2 no root is directly marked. The prior parity obstruction shows every touched tree has even negative count: all |z_r| divide Z with prime factors 1 mod8, so |z_r|==1 mod8; an internally affected root z_r==p_r==1 mod4 cannot be negative. Thus each touched tree has at least two incomparable marks, needs >=s+1 dyadic height (one marked path of height >=s plus a row outside it). Therefore for a low residual
    H>=R(s+1)>=(tau(u)-tau(v))(s+1).                   (5)
If r=omega(u)>=2 and s>=H-K for fixed integer K>=0, then
    H<= (2^(r-1)/(2^(r-1)-1))(K-1) <=2(K-1),
    Y<=2K+4.
A negative upper bound just means the class is impossible. In particular K<=35 contradicts Y>=76. Binary all-minus low cuts with s>=1 similarly require X>=R s: each affected tree has a path consuming >=s other-base (five) charge. If r>=2 and s>=X-K, then X<=2K. If s>X/2, binary R=1 and (4) applies.

Five: if s>= (Y+4)/2, (5) forces R=1 since H=Y-6. By (4), e=4q^alpha, g=4q^(alpha-1), kappa=lambda g. Since 2^s divides Q-Z and v2(A)=1, elementary LTE for the even difference gives
    s <= v2(5^(e-kappa)-1)-1 = 1+v2(e-kappa)
      = 3+v2(q-lambda) <= 3+log_2(q-1).
Thus q>2^(s-3). From e<2^Y and alpha>=2, log_2 q < (Y-2)/2 and s<(Y+4)/2, contradiction. Consequently any such deep all-minus small-residual cut forces e=4q, and entire nonbase root quotient (5^(4q)+1)/626 prime.

## 4. Fixed-deficit absolute bound without bounded index ratio
For ANY signed +/-1 five cut with small residual, whether all-minus or not, the valuation above in its general form implies
    s <=1+v2(N-kappa), hence N-kappa >= 2^(s-1).
Apply to full five source e=N. Then e>2^(s-1) since kappa>0. The previous refined all-size multiscale-parent bound (INVERSE_RATE.md) for actual single-five solutions is
    e/2^Y <= 73728/log_2 Y  (Y>=2^1024).
In particular if s>=Y-6-K (K>=0 integer), e/2^Y>2^(-K-7), and necessarily log_2 Y<73728*2^(K+7)=9*2^(K+20). This remains true for Y<2^1024 because K>=0. Thus
    X <= Y < 2^[9*2^(K+20)].                            (6)
This removes the previous additional hypothesis N/L<=B0 (where previous L denoted lcm of untouched orders). It bounds all parameter values in this fixed-deficit class, not unrestricted X. More generally all small-residual cuts must have
    H-s > log_2(log_2 Y) - log_2(73728) - 7,             (7)
for Y>=2^1024, giving unbounded deficit along any escaping sequence of small-residual cuts. Formula (6) relies on previous multiscale-parent inverse-rate theorem, not on any new external theorem.

## 5. Order matching and collapsed modal exteriors
For every signed +/-1 cut and every touched true root p_r, one has 0<|z_r|<p_r. Inductively, direct mark +/-1 shrinks. At an affected unmarked row, product of absolute shadow children is positive odd and at most original odd child product minus 2, so |m_v prod z_i-1|<=p_v-2m_v+2<p_v. All computed row values odd nonzero. Unaffected rows stay equal.

Assume low positive residual. Each touched common prime p|Q_g must divide some touched shadow |z_r| (because Q squarefree and all untouched p's different), hence p<p_r. In particular the largest touched root is missing from Q_g. More generally for any threshold B, product of touched common primes >=B divides the product of absolute shadow roots whose true labels exceed B. This does not assume shadow factorization is squarefree.

If also kappa|N then g=kappa, Z=Q_g squarefree, so touched shadow absolute values partition touched common primes into disjoint subsets, each assigned to a strictly larger true root. Sort touched roots p_1<...<p_R. Among the first k, at least k - (# common touched roots among first k-1) have absolute shadow 1: every nonunit shadow needs a distinct common prime smaller than its true label. Globally at least M0=omega(Q/Q_g) roots collapse to +/-1, since there are just R-M0 touched common primes. If a collapsed row is not directly marked, then m_v prod z_i-1=+/-1; -1 impossible, +1 implies m_v=2 and all |z_i|=1. Recursively EVERY visible unmarked row in its tree has multiplier 2. Thus at least M0 touched trees have entirely modal visible exteriors. For five all-minus cut s>=2 every collapsed tree has at least two marks; all visible ancestors have zero w, and each mark's own w>=d. Hence
    2 d M0 <= W=e-X-1, with d>=kappa-n+1.             (8)
This additional restriction uses kappa|N; no partition of new primes is claimed when kappa does not divide N.

## 6. Limits and provenance
The missing cyclotomic packet count is exact for every actual quotient, not an assertion of guaranteed prime order via primitive divisor results. (6) is genuine additional conditional absolute boundedness, requiring fixed deficit K and small residual, not a proof that either condition holds for some cut in every solution. Arbitrarily dispersed cuts, large residuals, growing deficit, and prime-index quotient cases have not been excluded. No unrestricted absolute bound on X, a, e, no H2 closure, no Lean or Left to Solve submission. Checker tests integer identities and combinatorial implications, not actual solution existence or nonexistence.

Sources (prior project proofs):
- Residual lattice: https://github.com/miracleyacchi-lab/open-math-research/tree/19a6cf9376d2bbafed5dedfe220351ce03a9de76/Erdos1052/Reports/quotient-residual-lattice-20261215
- Multiscale parent bound: https://github.com/miracleyacchi-lab/open-math-research/tree/b1232360d64048aea8046c70d57c418829a28dae/Erdos1052/Reports/multiscale-parent-loss-20261215 (INVERSE_RATE.md).
- Odd transfer and fixed structure: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
