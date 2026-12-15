# Small-leaf witnesses and subpower divisor-count bounds
2026-12-15 JST. Paper-level improvement of binary-global-charge-20261215, superlinear-packet-budget-20261215 and frontier-exit-obstruction-20261215. Each prime-power layer has a small leaf in terms of LOCAL cross-transfer, irrespective of boundary sizes. Disjointness gives polylogarithmic bounds for the number of odd index prime factors counted with multiplicity. Combining the same argument with cyclotomic normalization gives a subpower bound for the ENTIRE divisor count, uniformly over arbitrary binary dyadic layer and over the H2 five-side layers. These are bounds in terms of transfer, NOT absolute bounds on a,e,X,Y; no Lean or official node closure.

## 1. Setting and leaf lemma
For an actual single-five UPN n=2^a 5^e prod_P p, distinct ordinary odd primes P outside 5, unique ordinary supply in
(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p
gives disjoint descending complete ordinary forests, one per disjoint source factor. Each p+1=2^h_p 5^w_p prod(children). The abundance F of any subforest of ordinary labels is <2. For a complete ordinary forest with source factor Q, cancellation gives QF=2^H5^W (include direct source smooth factors in H,W). In particular for an odd binary packet H=sum h, W=direct five charge+sum w; for an odd five packet H=sum h,W=sum w. Global binary charge X and five height Y=floor(X log_2 5) dominate the respective sums.

Partition a complete forest into ascending paths by choosing one child at each nonleaf, as in Graham's path-cover method. Every path starts at a distinct leaf, and its labels grow p_next>=2p-1. The reciprocal sum of a path from p0 is <2/(p0-1). Every leaf is p=2^h5^w-1, h>=1,w>=0,p>=3; distinct leaves have distinct pairs. If all leaves >=P0>=1, then
    F-1 <= F ln F < 4 sum_leaves 1/(p-1)
         <=8 sum_{h>=1,w>=0,2^h5^w>=P0} (2^h5^w)^(-1)
         <48 P0^(-1/2).
The square-root bound follows by summing the unrestricted geometric series sum 2^(-h/2)5^(-w/2)<6. Empty forests have F=1 and satisfy the same upper bound. Hence for eta>=5,
    F-1 > (1/2) exp(-eta)  ==>  some leaf p<exp(4 eta).
Indeed 48 exp(-2 eta)<(1/2)exp(-eta). Such a leaf has h,w each <10 eta from ln(p+1)<5 eta and ln2,ln5>1/2. At most 144 eta^2 distinct leaf pairs can occur below that threshold. This is the key improvement over summing F-1: small leaves are an exclusive resource even though the number of large ordinary primes is unbounded.

## 2. Every prime-power layer, both sources, all dyadic valuations
Write E=a or e, beta=2 or5, E=b*u, b dyadic,u odd. For ANY q^j|u, put M=b*q^j,m=M/q,D=M-m,Q=(beta^M+1)/(beta^m+1). These factors are distinct cyclotomic packets for distinct q^j and have disjoint ordinary forests. The quotient is odd with nonempty ordinary support (preceding row-frontier-divisibility report, Section 1, including the b=1 case). Let J=W for beta=2, J=H for beta=5, ell=1+ln(8(J+3)), C0=10^12, eta=1000*C0^2*ell^2.
We prove a leaf p<exp(4 eta), without assuming anything about the cut G or its boundary.

Put S0=2^H5^W/beta^D=QF/beta^D and S1=(beta^m+1)2^H5^W/beta^M=(1+beta^(-M))F. As 1/2<Q/beta^D<1 and 1<=F<2, S0 is in (1/2,2). Its two exponents in 2,5 are bounded absolutely by 3J+2: for beta=2, |H-D|<3W+1; for beta=5, |W-D|<H+1. S0!=1 when beta=5 because H>0. For beta=2 and W>0 it is also nonunit. For beta=2,W=0 use the inherited all-size pure quotient classification (pure-quotient-closure-20261209): only (m,q)=(1,3),(1,5),(1,7),(2,3) are admissible, so M<=7 and the leaf bound already holds. This is a paper-level dependency, not re-formalized here.

For nonunit S0, Matveev's rational positive product-form theorem (degree one, height parameters 1 and 2) gives |S0-1|>exp(-C0 ell). See Theorem 3 of Bravo-Herrera, Mathematica Bohemica 145 (2020), pp.19-32; 1.4*30^6*3^4.5*2<C0 also dominates the two-base coefficient. If m>=4 C0 ell, use |S0-1|<=F-1+beta^(-m), giving F-1>(1/2)exp(-C0 ell); Section 1 applies.

Otherwise m<4 C0 ell. For S1, which is strictly >1, use 2,5,beta^m+1 with height parameters 1,2,2m+1. The exponent parameter B1=8(J+3)+m is strictly large enough. Set ell1=1+ln B1; ell1<=ell+ln(1+4 C0 ell)<40 ell, and 2m+1<9 C0 ell. Matveev yields S1-1>exp(-360 C0^2 ell^2). If M>=eta then S1-1<=F-1+2 beta^(-M) gives F-1>(1/2)exp(-360 C0^2 ell^2), so Section 1 again applies with eta. If M<eta every leaf is below an ordinary root <=Q<beta^M<exp(2 eta), proving the same result. Thus all cases give the small leaf, with no dependence on boundary primes, t,q,j,M.

For either source, substitute the total cross-transfer Jtot (X on the binary side, Y on the five side) for J in eta. Distinct q^j require distinct leaves. Hence
    Omega(oddpart(E)) <= 144 [1000*C0^2*(1+ln(8(Jtot+3)))^2]^2.
This is uniform in BOTH dyadic valuations and all odd prime magnitudes and multiplicities.

Boundary consequence: if M is even and 5 divides M, no leaf of the full forest can occur in the retained cut (there h=1,w=0). If M is even and 5 does not divide M, a full-forest leaf in the cut must be 2*5^w-1 with w>=ord_M(5). Therefore whenever ord_M(5)>4 eta/ln5 (or 2M+1>=exp(4 eta)), the small leaf lies OUTSIDE the cut, in the descendants of some boundary prime. This localizes a small leaf below an exit, without asserting that the exit prime itself is small.

## 3. Full divisor count: uniform threshold and constants
We now sharpen the earlier polynomial transfer bounds for T=tau(u). On the binary side allow any b=2^t; on the five side assume b<=4 as in the assigned H2. Set Jtot=X or Y, ell=1+ln(8(Jtot+5)), C=10^13, integer K=ceil(1000*C*ell)+17, and
    Nstar=ceil(2*10^12*C^4*ell^4).
Here K is a SELECTOR threshold, not a restriction on allowed primes. It is chosen from the total transfer and may be arbitrarily large. In every selection below we exhibit one nonempty smooth-leaf forest per selected d, with log leaf label bounded by 4 eta*, where eta*=100 C (K+1) ell. Indeed eta*<=100200 C^2 ell^2 (since K+1<=1002 C ell); the number of distinct leaves is <144 eta*^2<=Nstar. The prime-power bound from Section 2 (with C0=10^12) is also smaller than Nstar.

### 3a. Binary b=1,2 and five b<=4 (reuse nonvanishing lemmas)
Select A: d|u,d>1,c=d/rad(d)>=K; B: squarefree d>1 with all index prime divisors >=K. These two classes are disjoint. In the binary cases use the nonzero normalized rational forms from Sections 2-4 of binary-global-charge-20261215, with Q there replaced by K. That proof uses the positive sign-selected signed factor for b=2, and pure-case exclusion/ordinary normalization for b=1. Its estimates are valid for every K>=17 independent of T: |S-1|>exp(-3 C_old)(W+3)^(-C_old) with C_old<=10^12, and |S-1|<=F-1+8*2^(-(K-1)/2). The earlier five-source Section 3 (superlinear-packet-budget-20261215) gives |S-1|>exp(-C)(H+5)^(-C) and |S-1|<F-1+5*5^-K, with K>=2. The five b<=4 condition is used for its fixed smooth-core heights. Thus in each case |S-1|>exp(-C ell), whereas the normalization errors are <half that gap (K>=1000 C ell). Consequently F-1>(1/2)exp(-C ell) and Section 1 gives a leaf. The selected factors are disjoint across d, by ordinary multiplicity-one supply (including the signed factor selection).

### 3b. Binary b>=4, b<K: even-radical and squarefree selections
Select A' consisting of d>1 with EVEN omega(d) and c=d/rad(d)>=K. Select B as before, squarefree d>1 with all prime divisors >=K. For unsigned Q_d=Phi_(2d)(2^b), E_d=b phi(d), f=Q_d/2^E_d, use
    f=prod_{z|rad(d)} (1+2^(-bc z))^mu(rad(d)/z).
For A' the leading term is 1+x, x=2^(-bc); the remaining product is between 1-S and 1/(1-S) with S<=x^3/(1-x^2). This uses each z odd, and distinct z. Thus f>1 (x<=1/8), |f-1|<4x and S0=fF>1. Also 1/2<f<2. The exponents of S0=2^(H-E_d)5^W are bounded by 3W+3, and Matveev again gives >exp(-C ell); normalization error <8*2^(-bc) is below half the gap.

For B, let eps=mu(d), f0=(1+2^-b)^eps and S=fF/f0. The exact expression is
    S=2^(H-E_d+b*eps)5^W (2^b+1)^(-eps).
The integer 2^b+1>1 is odd and 5-free for b>=4, so S!=1 by a prime valuation. Since 1/2<f<2, F<2, |H-E_d|<=3W+3. An exponent bound is B1=8(Jtot+5)+b; ell1=1+ln B1<=ell+ln(1+K)<50 ell. The last base height is <b+1. Matveev gives |S-1|>exp(-50 C (b+1)ell). Removing z=1 leaves only z>=K, so |ln(f/f0)|<=2*2^(-bK), whence |S-1|<=F-1+8*2^(-bK). The normalization error is <half the gap since K>=1000 C ell and b>=4. Section 1 applies with eta=50 C(b+1)ell<=eta*. Thus N=|A' union B|<=Nstar. This avoids any unknown purity of mixed high-dyadic cyclotomic packets.

### 3c. Binary b>=K
Select all d>1 of EVEN omega(d). For every such d, m=b*c>=K, the positive leading-term argument of 3b gives F-1>(1/2)exp(-C ell). This requires no lower bound on the index primes or their multiplicities. Therefore the number of selected even-radical divisors is <=Nstar. When r=omega(u)<=1 use Section 2 directly. This case is especially strong: T<=[2(Nstar+1)]^(3/2); in fact the sharper count 144(C ell)^2 can be used in this particular inequality, giving T=O(ell^3) when r>=2. If r=1 all prime-power layers have m>=K and W>0 by the inherited pure-quotient classification, hence these layers also need small leaves with eta=C ell, giving the same O(ell^3) upper bound.

## 4. Counting and explicit subpower theorem
Put T=tau(u), r=omega(u), s=# index primes <K. The number of d with c<K is <=(K-1)2^r. Number of type B divisors is exactly 2^(r-s)-1, so 2^r<=(Nstar+1)2^pi(K-1).
For 3a, T<=Nstar+(K-1)2^r, hence T<=2K(Nstar+1)2^pi(K-1).
For binary 3b, let Te be all even-radical divisors including 1. Then Te<=Nstar+(K-1)2^r. For r>=2, Te>=T^(2/3)/2: if r even, the parity formula Te=(T+prod_{q|u}(1-v_q(u)))/2>=T/2; if r odd>=3, omit a prime with smallest v_q(u)+1<=T^(1/r), leaving an even number of index primes and at least T^(1-1/r)/2 even-radical divisors. Therefore T^(2/3)/2<=2K(Nstar+1)2^pi(K-1). The same parity bound applies in 3c with Te<=Nstar+1. For r<=1 Section 2 bounds T<=Nstar+1. All cases combine to
    T <= [4K(Nstar+1) 2^pi(K-1)]^(3/2).                (A)
This is uniform in all binary 2-adic strata and, for the five source, those with b<=4.

For explicit asymptotic comparison, elementary Chebyshev gives pi(z)<=7z/ln z for z>=2: the product of primes in (n,2n] divides binom(2n,n)<=4^n, so theta(z)<=4z ln2 by dyadic blocks and rounding z up to a power of 2; then pi(z)<=sqrt(z)+2 theta(z)/ln z, and ln z<=sqrt(z). Since K<=1001 C ell, K-1>=ell, Nstar+1<=3*10^12 C^4 ell^4, ell>e, formula (A) implies
    ln T <= 20000 C ell / ln ell.                      (B)
Indeed the log of 4K(Nstar+1) is <190+5 ln ell, which is <=195 ell/ln ell, and pi(K-1)<=7007 C ell/ln ell. This greatly strengthens previous fixed-power transfer lower bounds. In particular for every delta>0, T<=(Jtot+5)^delta for sufficiently large Jtot, effectively. Equivalently Jtot>=exp(c ln T ln ln T) for sufficiently large T with some effective c>0: if z=ln T and K0=20000 C, then ell>=z/K0 and ell>= (z/K0)ln(z/K0), for z/K0>1. No absolute bound on Jtot is claimed. This quantitative comparison would not follow from the earlier Jensen/sum-of-abundances bound alone.

## 5. Scope
The new mechanism is the distinct small-leaf count, the uniform prime-power bound using two normalizations with LOCAL transfer exponent, and the high-dyadic mixed-index selection. Section 3a inherits earlier mathematical nonvanishing lemmas, and Section 2 inherits the earlier pure classification; neither is formally verified here. All-size proofs, not exponent searches. For prime or bounded-divisor-count odd parts it does not cap the sizes of the index primes. Arbitrarily large X,Y and boundary roots remain possible at the level of these bounds. Therefore no unconditional absolute a/e bound or complete H2 proof.

Sources:
- Previous boundary theorem https://github.com/miracleyacchi-lab/open-math-research/tree/6907badc09a75f131e2e2ac9e0edaeca57ff5743/Erdos1052/Reports/frontier-exit-obstruction-20261215 .
- Inherited binary normalized forms: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/binary-global-charge-20261215/PROOF.md .
- Inherited five normalized forms: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/superlinear-packet-budget-20261215/PROOF.md .
- Pure quotient classification (read): https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/pure-quotient-closure-20261209/PROOF.md .
- Matveev, rational product-form estimate, Theorem 3, Bravo-Herrera (2020): https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf ; Graham path method https://www.fq.math.ca/Scanned/27-5/graham.pdf (the short smooth-leaf adaptation is proved in Section 1).

## 6. Verification
Two byte-identical Python replays: 386 source-blind exact smooth-leaf tail controls, 54 exact high-dyadic normalizations, 5456 exact divisor-count controls, 8 two-normalization admissible local packet identities including 3 pure unit-form exceptions, and exact coefficient arithmetic. The finite checks do not prove Matveev or substitute for the universal proof. SHA256SUMS covers the report, checker and log.
