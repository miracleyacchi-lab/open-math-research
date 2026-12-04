# Circular-residue compression for an individual source packet

2026-12-04 JST. Target unchanged: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Original H2 is open. Paper proofs, not formal acceptance. Starting ledger `c436af0a9b426789654ca042d944f37bab2a036c`; LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW, active imports, prior lattice-norm PROOF/MODULAR, simultaneous-compression and multiray/recurrent-path results consulted. Exact archived target `Erdos1052/Research/legacy/phase9/target_H2.txt`, blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`, checked. No new claim of literature-wide priority. The old lattice norm theorem required complete-source equality; this proof uses an arbitrary positive-polynomial ratio and a common circular residue cut instead. No previous regression counts counted again.

## 1. Setup and exact polynomial majorant

Use the exact balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p.  (E)

Here a,e>0, P consists of distinct primes other than 2,5. Ordinary valuations give complete hereditary forests and unique ordinary supply, including the source factors. Write beta=2 or 5 and gamma=7-beta. A packet A is a positive integer divisor of the corresponding source, with all of its ordinary root factors and their entire disjoint descendant trees included. Then

    A=c prod_s p_s, p_v+1=beta^h_v gamma^w_v prod_child p_child,
    c=gamma^v_gamma(A), F(S)=prod_v(1+1/p_v)<2.

The c factor is <=25 for actual binary packets (previous K04), <=2 for actual five-source packets. All results before explicit simplification hold with arbitrary c>=1. The packet need not be an entire source. For a proper odd quotient with upper index n dividing the source exponent with odd cofactor, A<beta^(n-d), and cancellation of ordinary factors gives beta^sum(h) gamma^sum(w)=(A/c)F(S)<2A/c. Hence sum(h)<=n-d. For a primitive factor at upper index n=bd, A divides beta^n+1, so sum(h)<=n+1; this weaker bound suffices. Thus N=|S|<=n+1+sum(w) since h_v+w_v>=1 at all ordinary vertices. This avoids transferring the full-source own-base budget to a smaller exponent without justification.

Fix any integer H>=2. Choose h_v=j_v H+delta_v with j_v>=0 integer and delta_v signed integer (nearest rounding is permitted). Let R=sum_v |delta_v|+3 sum_v w_v, E0=sum_v max(0,-delta_v), N=#vertices and L=#leaves. Define rational polynomials f_v(X)=beta^delta_v gamma^w_v X^j_v prod_child f_child(X)-1. They evaluate at beta^H to p_v. A subtree with all j=0 is a positive constant; otherwise its degree is the sum of j, with positive leading coefficient. A deepest positive-j vertex has value -1 at X=0 and tends to positive infinity; its positive real root yields value -1 at its parent, which also tends to positive infinity, and so on. Every nonconstant root polynomial therefore has a positive real root. Define P=beta^E0 c prod_s f_s. It is integral by recursively clearing negative delta powers: P_v=beta^max(0,delta_v) gamma^w_v X^j_v prod_child P_child-beta^E_v, where E_v=max(0,-delta_v)+sum_child E_child. In particular P(beta^H)=beta^E0 A.

For the coefficient l1 norm, use the prior path-majorant argument (reproduced here). Set u_v=beta^max(0,delta_v) gamma^w_v prod_child u_child+1 and a_v=u_v-1>=1. Then ||f_v||_1<=u_v and prod_root u_s=(prod_v beta^max(0,delta_v) gamma^w_v) prod_v (1+1/a_v). Choose one child at every internal vertex; this partitions the forest into L paths of lengths l_i>=1 with sum N. Up each chosen path a_parent>=a_child+1. Thus its correction product <=l_i+1 by telescoping. Set G=prod_i(l_i+1), with empty product 1. We have

    ||P||_1 <= c beta^R G,  G <= (N+1)^L,  E0<=R.                 (1)

We used gamma<=beta^3. If w=delta=0 at a leaf, then its prime is beta^(jH)-1. For beta=2 primality forces jH prime, j=1, and there is at most one such leaf (ordinary primes distinct). For beta=5 there is none: the leaf would be even and not an ordinary prime. Other leaves cost at least one unit R, so L<=R+1; for beta=5 each leaf has w>=1 (p+1 even), hence L<=R/3. With k exception vertices omitted from the own-base residual the corresponding bound is L<=R0+k+1. No fixed leaf, vertex, root or mark count is assumed.

## 2. Circular gap lemma for any positive-polynomial source ratio (new)

Let U,V be nonzero polynomials in Z_{>=0}[Y] (coefficients nonnegative). Suppose A=U(beta)/V(beta). Form the residue set S_H={t mod H : t in supp(U) union supp(V)} on the integer circle of length H. Let s=|S_H|>=1 and let g be the largest cyclic gap between consecutive residues, counting the sole gap as H if s=1. Then H<=s*g. Choose c0 in S_H immediately following a largest gap. For each t put

    t+H-c0 = H q_t+r_t,  q_t>=0,  0<=r_t<=H-g.

Indeed r_t=(t-c0) mod H, so cutting at c0 leaves all residues in [0,H-g]. Compress the monomials of U,V to U1,V1 by replacing Y^t by beta^r_t X^q_t, retaining the original coefficient. Both evaluate at beta^H to beta^(H-c0) times their original evaluations at beta, and are strictly positive for real X>0. Moreover ||U1||_1<=beta^(H-g)||U||_1 and similarly for V1. In particular

    Z=P V1-beta^E0 U1,  Z(beta^H)=0.

If P is nonconstant, it has a positive real root, at which Z is nonzero since U1 is positive. Hence Z is a nonzero integral polynomial. Every such polynomial vanishing at integer x>=2 has norm >=x+1: if its degree is D>=1 with leading coefficient c_D, then |c_D|x^D<=x^(D-1) sum_(j<D)|c_j|, and |c_D|>=1. Combining with (1) yields the new exact inequality

    beta^g < beta^R (c G ||V||_1+||U||_1).                         (2)

If P is constant (all j=0), cancellation of ordinary factors or multiplication of the vertex inequalities p_v<beta^h_v gamma^w_v prod_child p_child gives instead

    A <= c beta^R.                                                (3)

This also holds for the empty forest. Neither equality of the packet to the entire source nor any bound on the number of marks is needed. It would be incorrect to infer (2) in the constant branch without showing nonzero Z. Independent nearest rounding of the source exponents can occupy nearly the full coefficient-width budget; the COMMON cut is essential.

## 3. All proper odd quotients: at most three residues

Let A=(beta^n+1)/(beta^d+1), with n/d an odd integer >=3, and 2<=H<=n. Here U=Y^n+1, V=Y^d+1. The residue set is {0,n mod H,d mod H}; s<=3. Define ell(x)=bitlength(x) for positive integer x and D_q=L ell(N+1)+ell(2c+2). In the nonconstant case (2) gives g<R+D_q, so H<s(R+D_q). In the constant case, A>beta^(n-d)/2 and (3) imply n-d<R+log_beta(2c)<R+D_q. Since 3d<=n and H<=n, H<=3(n-d)/2. If s>=2 this gives H<s(R+D_q). If s=1 then H|d and H<=d<=n-d, giving the same strict bound. Consequently, in ALL cases,

    H < s(R+D_q) <= 3(R+D_q).                                     (4)

If H divides either n or d, s<=2; if it divides both, s=1. Unlike the previous whole-source result, (4) holds when the complete packet is just a proper quotient. It imposes no conditions on other packets. In actual E, with c<=25, N<=n+1+R/3 and L<=R+1, an explicit simplification is

    H < 3[R+(R+1) ell(n+2+floor(R/3))+6].                         (5)

In particular take n=a or e and d=n/q for any odd prime divisor q of n; this is a condition only on that quotient's descendant forest.

## 4. Arbitrary primitive packet, unrestricted radical size at aligned scales

Let n=bd with b a power of 2 and d odd, A=Phi_(2bd)(beta). Let k=omega(d), m=n/rad(d), T=2^max(0,k-1). The standard Möbius inversion of beta^(bv)+1 over v|d gives

    U=prod_(v|d,mu(d/v)=+1)(1+Y^(bv)),
    V=prod_(v|d,mu(d/v)=-1)(1+Y^(bv)), A=U(beta)/V(beta).

Both have at most T factors, and l1 norms at most 2^T, also for d=1. Each nonzero exponent is a multiple of m. The union of supports has size <=2^(T+1). Thus g>=max(gcd(H,m), H/2^(T+1)), and g=H if H|m. Define D_p=L ell(N+1)+T+ell(3c+2). In the nonconstant case (2) gives g<R+D_p. For the constant case the cyclotomic degree is B=b phi(d)=m phi(rad(d)). Its normalized value is a signed product of (1+beta^(-mv)), v distinct divisors of rad(d). The denominator is <3: the v=1 factor is <=3/2, and for v>=2 the sum of beta^(-mv) is <=1/2, so the product of (1+x_v) <=1/(1-sum x_v)<=2 (strict for finite nonempty terms). Thus A>beta^B/3 and (3) implies B<R+log_beta(3c). We obtain the unconditional packet-local dichotomy

    g<R+D_p  OR  b phi(d)<R+log_beta(3c).                           (6)

In fact the first alternative holds when P is nonconstant, the second when constant. For every H>=2, gcd(H,m)<=m<=b phi(d), so both alternatives imply

    gcd(H,m) < R+D_p.                                             (7)

In particular if H|m, H<R+D_p, regardless of k. Equation (6) also applies with arbitrary H not dividing m; no claim that a favorable gap always exists.

## 5. Explicit finite upper bounds for growing lattice structures

Assume actual E, C a nonnegative integer, 0<=theta<alpha<=1 fixed rationals, R<=C n^theta. For a proper quotient with H>=n^alpha, put j=floor(log2 n), B0=ell(C+2)+10, Delta=alpha-theta. By (5) and N+1<=(C+2)n for n>=2, we have 2^(Delta*j)<6(C+1)(j+B0) (generous constants). Choose an integer j0>=ceil(2/Delta) satisfying 2^(Delta*j0)>=6(C+1)(j0+B0). This comparison holds thereafter since 2^Delta>1+Delta/2>=1+1/(j+B0); such j0 exists. Thus n<2^j0. No bound on the number of marks, their individual values, other packets or the total transfer is used.

For a primitive packet assume g>=n^alpha (in particular this holds when H|m and H>=n^alpha, or gcd(H,m)>=n^alpha). Choose eps=min(alpha,1-theta)/2, P0=2^ceil(1/eps). For every odd d, 2^k<=2^P0 n^eps: at most P0 distinct primes are smaller than P0, and each remaining prime contributes at least 2 to its eps-th power. Also b phi(d)>=n/2^k. If P is nonconstant, (6) gives

    2^(alpha*j) < (C+1) 2^(theta*(j+1))(j+B0)+2^(P0+eps*(j+1)),

using T<=2^k. If P is constant, (6) gives n^(1-eps-theta)<2^P0(C+7), since log_beta(3c)<7. Take j0>=ceil(2/Delta) satisfying all three

    2^(Delta*j0) >= 4(C+1)(j0+B0),
    (alpha-eps)j0 >= P0+2,
    (1-eps-theta)j0 >= P0+ell(C+7).

Then the first two make the nonconstant RHS <=2^(alpha*j) for all j>=j0, and the third excludes the constant branch. Thus n<2^j0. All powers can be compared exactly by raising to the rational denominators; independent.py computes the dyadic cutoff without expanding huge powers of 2. For C=1, alpha=2/3,theta=1/3, the quotient cap is n<2^27; primitive cap under the stated gap hypothesis n<2^36. For C=1, alpha=1,theta=1/2, the caps are 2^17 and 2^80. These are upper bounds within the precise hypotheses, not universal numeric bounds for H2.

Another sufficient case does not require alignment: H>=n^alpha and k<=eta log_2(log_2 n) with fixed 0<=eta<1. Then log_2 s<=T+1<=(log_2 n)^eta+1=o(log n), so g>=H/s>=n^(alpha-Delta/2) for sufficiently large n. To make this effective use j>=max(ceil(4/Delta),ceil((8/Delta)^(1/(1-eta)))) (since (j+1)^eta+1<=2j^eta+1<=Delta*j/2). Apply the primitive cap with alpha replaced by (alpha+theta)/2 and take the maximum cutoff. This allows k itself to grow, and arbitrarily many marked vertices; it is still conditional.

## 6. Quotient with arbitrary lattice marks and independent exceptions

For the proper quotient above, fix integer 2<=B<=n and k exception vertices. All unexceptional h=jB+delta (signed), j>=0; R0=sum_unexceptional|delta|+3sum_all w, V0=n+1+R0, U0=1+R0+D_q. Keep the OLD L,N in D_q; L<=R0+k+1. For k>=1 put Q0=12(k+1), M=Q0^k. We claim

    B < 8 M U0   OR   B^2 < 8 M^2 V0.                              (8)

If B<2M trivial. Otherwise residue-box pigeonhole (partition [0,1)^k into Q0^k boxes, compare M+1 multiples of the exception ratios h_i/B) gives 1<=q<=M, J_i>=0 with |q h_i/B-J_i|<1/Q0. Write B=qH+s0,0<=s0<q,H>=2. Unexceptional new j'=qj,delta'=delta+j s0; exception j'=J_i,delta'=h_i-J_i H. Since sum h<=n+1,

    q R' <= M R0 + kB/Q0 + M^2 V0/B + Mk/Q0.

Apply (4) at the new scale H and multiply by q, retaining the old forest. Using 3k/Q0<1/4,s0<M gives

    (3/4)B < 3M(R0+D_q)+(5/4)M+3M^2 V0/B,
    B < 4M U0 +4M^2 V0/B.

This proves (8). If q|B then the s0 terms vanish and B<4M(R0+D_q). With k=0 use (4) directly. This is a quotient-local extension of prior full-source lattice-exception compression, not a new proof of the prior theorem.

For fixed k>=1, R0<=C n^theta, B>=n^alpha and alpha>max(theta,1/2), (8) yields an effective bound: U0<=(C+k+2)n^theta(j+B0), V0<=(C+2)n, hence either 2^((alpha-theta)j)<8M(C+k+2)(j+B0) or 2^((2alpha-1)j)<8M^2(C+2). Choose j0>=ceil(2/(alpha-theta)) at which both comparisons reverse; monotonicity as before gives n<2^j0. Even k<=lambda log n/log log n is allowed if alpha>max(theta,1/2)+lambda, since M<=n^(lambda+o(1)). Other packets need not have small residuals or few exceptions.

## 7. Exact limitations and verification

With bounded X, the binary opposite-base charge in any packet is bounded by X; with unbounded X the theorem still applies to any qualifying packet without bounding the global transfer. In either case a favorable lattice/gap or exception budget has NOT been derived from (E) for every solution. If all relevant packets have diffuse own-base heights, or if the opposite-base charge is linear, the caps may give no contradiction. Radical size is not bounded in (7) and the aligned-scale finiteness result, but large gcd/scale is not forced. In particular we have not proved an absolute bound for all a,e or the original H2, nor ruled out general multiray/infinite-leaf limits. No completion-percentage increase asserted. Prior fixed-X/leaf and finite local exclusions not recounted.

verify.py checks exact integer polynomials, 30 admissible small isolated packets, all tested scales and 3560 arbitrary circular covers with brute-force optimal rotation, 600 synthetic branching norm identities. independent.py uses rational SymPy polynomials, a different tie rule and path choice, 180 symbolic controls and 400 exception-approximation budgets (56 exact divisions), 72 cutoff endpoints. Both final runs independently reproduced byte-identical outputs. Small isolated packet cases are not claimed to be H2 examples. The determinant/positive-root reasoning is a paper argument; the finite controls are not a substitute for it. Local Lean/Lake/Elan/leanchecker unavailable (exit127); arithmetic-only candidate in ResearchVerification/Erdos1052/CircularPacketArithmetic.lean, five declarations, not the full forest theorem. No official checker/submission or role change. Prior lattice-norm CI run 47260238959 failed because of deprecated push_neg warning under --wfail, NOT an observed false arithmetic theorem. Replacement push Not at hn committed 050adbba9886e7e476728c0e1c74c6c25c81c46f; new exact-commit verification still required.
