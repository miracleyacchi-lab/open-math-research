# Complementary mantissas in binary source factors (2026-12-12)
Paper proof, using the p-adic Subspace Theorem. Ineffective; no Lean or official checker, no official closure. Targets: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, its 8|e sibling, ancestors and general UPN. Both e parities; no leaf or exception bound assumed.

## Theorem
Fix positive odd C, odd B>=5, Lambda>=2, D>=1 and 0<=eta<1/3. For odd P,Q>=3, a>=1, H>=K>=0 integers, assume CPQ=2^a+1, normalized P/2^H,Q/2^K in [2,Lambda], and c=P+2^(H-K)Q-B*2^H satisfies |c|<=D*2^(eta H). Then H and a are bounded. Finite unions allow bounded C,B. No primality required.

Proof: suppose H tends to infinity. Set d=H-K, X=2^H, j=a-H-K. Normalized product implies 2<=j<=log2(C Lambda^2); fix j on a subsequence. Modulo 2^d, CcQ=1. The integer CcQ-1 is nonzero since Q>=3. Hence
2^d<=|CcQ-1|<=(CD Lambda+1)2^(eta H+K),
so K>=((1-eta)H-log2(CD Lambda+1))/2.
Set Y=C|P-2^d Q|, A=C^2 B^2-4C*2^j. Expansion gives
Y^2=A X^2+2C^2 B c X+C^2 c^2-4C*2^d.
A is nonnegative by the limit Y^2/X^2, and odd, so positive. It cannot be a square: take normalized limits x,y>=2 with x+y=B, xy=2^j/C. If A square, x,y rational, having the same reduced denominator v by their integral sum. Write x=u/v,y=w/v; the product is reduced, so v^2=C and uw=2^j. Since u+w=Bv is odd, one numerator is odd and therefore 1, impossible with x,y>=2.
Let alpha=sqrt(A), kappa=C^2 B/alpha, E=Y-alpha X-kappa c. Then
E(Y+alpha X+kappa c)=(C^2-kappa^2)c^2-4C*2^d.
Second factor is asymptotic to 2 alpha X, so |E|=O((c^2+2^d)/X).
For c nonzero, apply the p-adic Subspace Theorem at infinity and 2 to (Y,X,c), with independent archimedean forms (E,X,c) and 2-adic coordinate forms. Product of absolute values <=|E||c|, by |X|_2=1/X and other coordinate absolute values <=1. This is O(2^(-(1-3eta)H)+2^(-(1-3eta)H/2)). Norm asymptotic to X. Divide by gcd (power of 2), preserving product and not increasing norm. Thus vectors lie in finitely many proper rational subspaces. Infinite subsequence has rY+sX+tc=0 for fixed rational coefficients not all zero. Divide by X: r alpha+s=0, hence r=s=0 and tc=0, impossible. If infinitely c=0, congruence forces d=0. Apply two-dimensional theorem to (Y,X), forms (Y-alpha X,X), coordinate forms at 2; product O(X^-1), again contradicting irrational slope. H bounded implies a bounded. Consequently for any H-divergent family of this source geometry with fixed bounded C,B,Lambda, liminf log2|c|/H>=1/3 (log2 0=-infinity).

External theorem: J.-H. Evertse, The p-adic Subspace Theorem (2011), Theorem 1.1, https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf . No effective numerical bound claimed.

## Application
Pure dyadic upward paths z_next=2^h z-1 starting at s,t>=3 odd have endpoints P=2^H(s-alpha_H), Q=2^K(t-beta_K), where alpha_H,beta_K are sums of 2^-i over cumulative height markers, in [0,1). For actual source factors CPQ=2^a+1, choose B=s+t-1; then c=2^H(1-alpha_H-beta_K). Bounded seeds and cofactor C and normalized defect <=D*2^(-(1-eta)H) therefore give finiteness, including exact complementary marker sets partitioning {1,...,H} (c=1). No periodicity, equal-word or length restriction. Applies to actual H2 ordinary roots and any UPN with two unsplit prime-power source factors of this geometry; other repeated bases unrestricted. Bounded a bounds number of odd components by a+1 via v2, and fixed component count gives finiteness: sorted prefix abundance F<2 with <=k remaining requires F(1+1/z)^k>=2 for the next component z, hence a finite branching bound. F=2 allows no further component.

## Audit
Cofactor/seed bounds and near-complement geometry are not forced by actual H2. No L,K or general a bound, no official node closed. Prior near-correlated-rays-20261208 (near equality) and synchronized-path-complexity-20261212 (common word) compared; complementary sum differs, exhaustive novelty unestablished. Exact parent/children from merged #42923/#169273 read; latter reduction only. Public parent/child status checked, full archive/lease/PR audit incomplete. No new active Lean imports. Exact local Python and independent Node BigInt (twice each) matched 389 factor triples, 4278 congruence/discriminant profiles, 510 synthetic marker pairs and 9160 rational controls; published replay is the separately executed connector variant, twice matched. Counts overlap; arithmetic regression only, no H2 witness, not verification of the external theorem. No measured allocation ratio.
