# Crystal components: absolute irreducibility and a geometric genus lower bound (2026-12-17 JST)

Status: partial mathematical proof, not a solution of the conjecture; no Lean or official-checker run. Previous research: ../2026-12-17-effective-degree/PROOF.md (main snapshot 2bdc7ae35bb070ce23d65da74a11edb0dbcb50ea). The interrupted previous turn's packet is present on main, including its six finite checks. Original conjecture: Abrate, Barbero, Cerruti, Murru, The Biharmonic Mean, https://arxiv.org/abs/1601.03081. Targets: https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R3.H3 and https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H2. No new official submission or fully refreshed target status. No priority claim or exhaustive literature deduplication.

## A. A simultaneous 2-adic rescaling

Write t_0=0, t_1=1, t_(i+1)=(X-2)t_i-t_(i-1)+1, P_i(X)=2X*t_i*(2t_i-1)-1. Set F_i=(P_i+1)/2=X*(2t_i^2-t_i). For i>=2, t_i is monic integral of degree i-1. Thus F_i has degree N=2i-1, leading coefficient 2; all coefficients in degrees >i are even, and the coefficient at degree i is odd (modulo 2, F_i=-X*t_i).

Fix ANY 2<=i<j, put N=2i-1, M=2j-1 and E=(i-1)*M. Let K=Q_2(pi), pi^E=2. Eisenstein implies that pi is a uniformizer, the residue field is F_2, and v_pi(c)=E*v_2(c) for c in Q_2. Rescale the collision curve by X_original=pi^(-M)*X, Y_original=pi^(-N)*Y and multiply by pi^(i*M). The resulting equation is G(X,Y)=0, where

 G=pi^(i*M)*(F_j(pi^(-N)*Y)-F_i(pi^(-M)*X)).

G has integral coefficients and is monic in Y of degree M. Indeed a nonzero coefficient c of F_i at degree k has scaled valuation E*v_2(c)+(i-k)*M: it is zero exactly for k=i,N, positive for all other nonzero coefficients. For F_j the corresponding valuation is E*v_2(c)+i*M-N*k. For k<=j it is at least i*M-N*j=j-i>0; for j<k<=M it is at least (M-k)*N, with equality zero at k=M. Consequently the reduction is exactly

 G_bar=Y^M+X^N+X^i.

The formula also works for F_i-F_j equal to an integral constant: the constant disappears in this reduction. No size or coprimality conditions on i,j are used.

## B. Absolute irreducibility

In characteristic 2 write i-1=2^s*r with r odd. Over an algebraic closure of the residue field, X^N+X^i=X^i*(X^r+1)^(2^s). The r distinct nonzero roots have multiplicity 2^s, coprime to M (which is odd). At any such root, with the corresponding discrete valuation on the rational function field, a root y of Y^M=X^N+X^i has valuation 2^s/M in an extension with the base valuation normalized to have group Z. Its denominator in lowest terms is M, so the ramification index and the extension degree are at least M. Since the polynomial has degree M, it is irreducible over the algebraically closed residue field's rational function field. Being monic in Y, it is absolutely irreducible as a bivariate polynomial.

The lift G is likewise absolutely irreducible. Otherwise a factorization over a finite extension L/K can be normalized to have both factors monic in Y: their leading coefficients in L[X] multiply to 1, hence are constants. Neither factor can have Y-degree zero. The Gauss coefficient valuation is additive on products (reduce primitive polynomials over the residue field). Both monic factors have coefficient minimum <=0; their product G has minimum 0, so both have minimum 0. Thus the factors are integral, and reduction preserves both positive Y-degrees, contradicting absolute irreducibility of G_bar. Invert the scaling to obtain absolute irreducibility of P_i(X)-P_j(Y) over Q (and over C by extension of algebraically closed characteristic-zero fields).

## C. Explicit genus lower bound, including coprime degrees

Let g_ij be the geometric genus of the collision curve, equivalently the genus of its smooth projective model over Q. Let g_bar be the geometric genus of the reduced curve. The monic equation G and its irreducible reduction of the same Y-degree provide a regular reduction of the valued function field K(X,Y) over K: extend the Gauss valuation on K(X); reduction of the monic equation forces a residual extension of degree M, equal to the generic extension degree. Both constant fields are the respective base fields by geometric integrality. Apply Green--Roquette, An introduction to Deuring's theory of constant reductions, Contemporary Mathematics 767 (2021), DOI 10.1090/conm/767/15398, section 2, equations (14)-(18), and Theorem 13 with Remark 14, https://www.mathi.uni-heidelberg.de/~roquette/2021conm15398.pdf . In their sign convention chi=1-g when constants are unchanged; their inequality gives g_ij>=g_bar. This uses a regular reduction, not an assertion that the affine or projective plane model is smooth.

The reduced function field is the tame Kummer extension Y^M=X^i*(X^r+1)^(2^s) of degree M. Over the algebraically closed residue field, a place at which the right side has order a has gcd(M,a) places above it, each with ramification index M/gcd(M,a). To see this, in the completed local field factor the right side into a parameter to the a-th power times a unit; the unit has an M-th root by Hensel's lemma since M is odd. The monomial equation then has gcd(M,a) irreducible factors with those ramification indices. All these ramification indices are prime to the characteristic. Only X=0 (order i), the r nonzero roots (order 2^s), and infinity (order -N) contribute. Riemann--Hurwitz gives

 2*g_bar-2 = -2*M + (M-gcd(M,i)) + r*(M-1) + (M-gcd(M,N)).

Hence for every 2<=i<j,

 g_ij >= g_bar = 1 + (r*(M-1)-gcd(M,i)-gcd(M,N))/2 >= 2.

For the last inequality, both gcds are proper divisors of the odd integer M (since i<N<M), and so each is at most M/3. Since r>=1, g_bar >= (M+3)/6 >1 as M>=5; it is an integer. In particular the genus tends to infinity uniformly as j tends to infinity. No hypothesis on gcd(N,M) appears. The same result holds for integral translates from section A.

## D. Finiteness of rational points over any fixed number field

Faltings's theorem now implies that for every fixed pair i<j and every fixed number field k the set of pairs (x,y) in k^2 with P_i(x)=P_j(y) is finite. Apply it to the smooth projective geometrically integral model, noting that the singular affine points form a finite set and the nonsingular ones lift to the model. A reference for the theorem and its ineffectivity: M. Stoll, Determining the Rational Points on a Curve of Genus 2 and Mordell--Weil Rank 1, https://epubs.siam.org/doi/full/10.1137/25M1804650, introduction. This strengthens the prior Bilu--Tichy conclusion (fixed bounded denominators). It is not an effective bound for coprime-degree pairs, nor is it a bound uniform over all index pairs. Growing genus does not rule out even one positive integer point. The point (0,0) already belongs to every such curve, illustrating why absence of all rational points is not the right goal.

## E. Verification and next obstacle

Independent finite exact integer checks in verify.py: polynomial_cases=79, index_pairs=3081, nonzero_coefficient_valuations=499122, PASS. These check the coefficient valuations after scaling and the stated numerical genus inequality, not the external algebraic-geometry theorems or a complete uniqueness proof. No genus was computed by a CAS for the characteristic-zero curves, no Lean check, and no global parameter or index bound. The argument above is mathematical and independent of the finite diagnostics. The remaining task is to rule out all positive integer points p>q>=4, including unbounded coprime-degree pairs; absolute irreducibility and rational finiteness alone do not do this.
