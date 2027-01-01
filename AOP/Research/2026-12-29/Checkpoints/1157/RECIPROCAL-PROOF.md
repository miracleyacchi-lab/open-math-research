# Actual projective-frame h+1 ordinary owners at smallest noninteger population: reciprocal Vandermonde head theorem

2027-01-01 JST. New exact ordinary/auxiliary rank at low quotient t/h=1+1/h for arbitrarily large h in explicit congruence classes. Physical common scalar interpolation theorem, not an h-by-h finite seed. Purely symbolic, no actual finite tensor tests. Independent math review requested. Remaining h congruence classes / free-strip counts not asserted; no full AOP or Lean claim.

## 1. Local theorem

Let h>=4 be EVEN with h≡0 or2 mod6 (so h+1=n odd and n≠5 mod6). Format (h,n,n), t=n=h+1 ordinary actual tangents and u arbitrary nonnegative true first-axis radial pure-core auxiliary fibers, zero other aux. Then generic affine rank
 min(h n², n(h+2n−2)+h u).
We explicitly prove full span at the unique residual required integer u0=(h+1)(h−2)=h²−h−2; since the raw conormal dimension =h u0, every prefix yields exact rank. This is genuinely low quotient independent-owner shape M=N=t, not large quotient coordinate degeneration. No finite rank seed.

## 2. Actual first projective frame and common pure radial Vandermonde

Index n ordinary owners by i=0,1,...,h. Choose actual first-axis owner vectors x_i=e_i for 1<=i<=h, x0=ones (actual projective frame), other A/B core labels y_i=e_i, z_i=e_i in their respective n-dimensional core factors. Ordinary A-arm imposes conormal H_{ii}=0 for every head center and first-axis coord. For each first-axis component k=1..h, the actual ordinary other arms of owner k impose that component zero along row k and col k. The actual other arms of owner0 impose sum of all h component matrices zero along row0 and col0. These are exactly literal ordinary tangent constraints of chosen physical marks; no free coordinates. 
Let Ω={(i,j):i≠j}, P=|Ω|=n(n−1)=h(h+1). Choose nonzero scalar parameters λ0,..,λh such that ξ_{ij}=λ_i/λ_j are pairwise distinct for all offdiag pairs (generic open exists). For s=0,...,u0−1 take literal actual pure auxiliary core
 y^{(s)}=(λ_i^s)_i, z^{(s)}=(λ_j^(−s))_j.
Then for each component its independent coefficients v_{ij} on Ω satisfy evaluation equations Σ v_{ij} ξ_{ij}^s=0, a common actual Vandermonde (same physical y,z across all components). Denote K this scalar kernel. Dimension P−u0=2h+2=H because distinct ξ, evaluation rank u0 (ordinary Vandermonde). For each owner i define K_i={v∈K: row i and col i all zero}. Actual full marked conormal is the set of h component vectors v_k∈K_k (k1..h) with sum Σ v_k∈K_0. Thus if K_0⊕...⊕K_h=K, true conormal zero. This is real projective-frame common interpolation, not independently chosen kernel subspaces.
 
## 3. Lagrange polynomial representation of true common kernels

Let nonzero Lagrange denominator weight w_e=∏_{e'∈Ω,e'≠e}(ξ_e−ξ_e')^{-1}. For every polynomial P(X) of degree <H, v_e=w_e P(ξ_e) belongs K: for s<u0 degree P·X^s <= H−1+u0−1=P_count−2, so coefficient of degree P_count−1 in its Lagrange interpolation on all ξ is zero, exactly Σ w_e P(ξ_e)ξ_e^s=0. Map injective because degree <H<P distinct points (for h≥4); dimensions H same, hence isomorphism. In this actual representation, K_i exactly polynomials divisible by
 F_i(X)=∏_{j≠i}(X−λ_i/λ_j)(X−λ_j/λ_i),
 degree2(n−1)=2h. Indeed the deleted row/col roots are distinct and w_e nonzero. H=2h+2, so K_i corresponds to span{F_i, X F_i}, dimension2. Therefore direct sum iff these 2(h+1) polynomials form a basis in degree ≤2h+1.

Each F_i reciprocal-pair monic with constant1, hence palindromic of degree2h. Put T=X+1/X, 
 G_i(T)=∏_{j≠i}(T−(λ_i/λ_j+λ_j/λ_i)),
 F_i(X)=X^h G_i(X+1/X).
Map G degree≤h to palindromic polynomials degree≤2h is linear isomorphism (injective by leading degree of each power, both dim h+1). Let P_h denote this palindromic space. If G_i independent, then all F_i span P_h. Furthermore P_h∩X P_h={0}: if polynomial f palindromic coefficients a_j=a_{2h−j} and f=X g with g palindromic degree≤2h, then additionally a_j=a_{2h+2−j} for 1<=j<=2h+1, and a0=a_(2h+1)=0 (out-of-range coeff zero). Combining gives a1=0 and a2=a_(2h)=a0=0, recurrence a_j=a_(j+2) whenever defined; all vanish. Thus basis F_i, XF_i follows from G_i independence. This step uses actual reciprocal structure of our physical Vandermonde points, not general-position MDS assumption.

## 4. Exact symbolic G_i independence via roots-of-unity squared-distance limit

Take n=h+1 odd not congruent5 mod6, choose distinct all n-th roots of unity ω_i. Let λ_i=1+ε ω_i, generic small nonzero ε. Then
 s_ij=λ_i/λ_j+λ_j/λ_i = 2+(λ_i−λ_j)^2/(λ_i λ_j),
 so (s_ij−2)/ε² → (ω_i−ω_j)^2.
Rescale variable T=2+ε²Y and divide G_i by ε^(2h), now polynomials tend to
 D_i(Y)=∏_{j≠i}(Y−(ω_i−ω_j)^2).
If these n polynomials degree h independent, nonzero determinant persists at some ε nonzero (finite coefficient limit implies determinant not identically zero). Then G_i independent for that actual λ, hence on a nonempty polynomial/rational rank-open. Independently all offdiag ratios ξ distinct is nonempty open on (C*)^n: equality λ_iλ_l=λ_kλ_j for distinct offdiag pairs is nonidentical polynomial (only identical pair or diagonal trivial), avoid all finite collisions. Intersect both opens in irreducible parameter space. We do NOT require ratios distinct at the limiting ω configuration, nor x/λ special assumptions in proof outside this true witness.

Cyclic symmetry: fix ω0=1. For all i, labels j≠i multiply entire root set by ω_i because quotient ω_j/ω_i runs over all roots except1. Hence
 D_i(Y)=ω_i^(2h) D_0(Y/ω_i²).
If D_0(Y)=Σ_{k=0}^h c_k Y^k with every c_k nonzero, coefficient matrix c_k ω_i^{2(h−k)} is Fourier/Vandermonde invertible because n odd gives gcd(2,n)=1, distinct exponent residues (0…h). Need prove ALL c_k nonzero exactly in stated congruence classes.

Let P(Z)=Z^n−1. Then for scalar W,
 P(1+W) P(1−W)
 = (1−W²)^n−(1+W)^n−(1−W)^n+1.
Factoring P over roots ω gives this equal, up to nonzero global sign, to W² ∏_{j≠0}(W²−(1−ω_j)^2)= W² D_0(W²) (sign actually (−1)^n, irrelevant). Thus c_{j−1} up to sign equals
 b_j=(-1)^j binom(n,j)−2 binom(n,2j), j=1..n,
 with binomial zero outside range. For j odd always negative nonzero. For j even with 2j>n, second term zero, nonzero. For j even with 2j<=n, potential cancellation iff binom(n,2j)/binom(n,j)=1/2. For FIXED j>=1, ratio = j!/(2j)! times product of j consecutive positive factors n−2j+1,...,n−j, strictly increasing in n>=2j. At n=3j−1, binom(n,2j)=binom(n,j−1) and ratio =j/(n−j+1)=1/2. Hence equality occurs only n=3j−1. For j even this is n≡5 mod6, expressly excluded. Thus all coefficients nonzero, Fourier basis independent. This proves actual G_i independent for all even h≡0 or2 mod6, arbitrary size, no numerical h scan. For h≡4 mod6 this specialization has a zero coefficient (n=3j−1 even j) and cannot be used; NOT a proof of true generic marked defect. For h odd n even exponent map not distinct, also chart limit not sufficient. No inference on those cases.

## 5. Actual full rank and prefixes

Combining §3–4, choose actual λ with G_i independent and offdiag ratios all distinct. K_i direct sum=K; actual ordinary frame component vectors v_k∈K_k with sum in K0 hence all zero. The u0 true pure radial pairs in §2 therefore give conormal0, actual ambient rank at that witness. Raw conormal after t ordinary tangents is 
 h n²−n(h+2n−2)= h(h+1)(h−2)=h u0;
equivalently direct actual independent owner basis chart. Universal ordinary raw upper implies at least this conormal dimension; full span after u0 h radial equations implies equality and all those radial rows independent modulo true ordinary tangent rows. Hence every prefix gives rank increment h exactly, and appending after saturation preserves full. All u generic exact by actual true nonzero minors, unrestricted physical mark open. This avoids requiring actual chosen frame first vectors generic outside its witness. No independent arbitrary evaluation vector assumed, row/col products are explicit λ_i^s λ_j^(−s).

## 6. Ordinary perfect low-quotient unbounded denominator family

For any h even>=6 with h≡0 or2 mod6, take sorted ordinary
 A=B=h+1, C=h(h−1), S=h(h+1), R=h²−1.
Exact ell=AB/S=(h+1)/h=1+1/h, reduced denominator h arbitrarily growing (and >=5). t=h ell=h+1=M=N independently owned, and child outside ordinary count u=R−t=(h+1)(h−2)=u0 exactly. Actual current local theorem gives FULL (h,A,B) child. Since h|C split original largest vector factor into h−1 width-h slabs, each owns h+1 ordinary points. Outside labels contribute literal chosen-axis fibers over their freely variable common A/B core labels. Each child true rank-full open pulls back nonempty to common supported parameter product (each child's exact physical list freely ranges); finite intersection nonempty. Original tangent span direct sum of full slabs, exact ambient at R, all ordinary ranks by removal/appending and unrestricted generic nonzero minors. 
Old q<=4 alternative-axis gate not applicable: q_C=h>4, other axes p_A=p_B=h−1 integer but 2(h−1)>h+1 for h>3, failing width2 population bound. Earlier high quotient coordinate gates inapplicable since floor ell=1. Thus genuine new low population arbitrary-h family beyond those gates, no external novelty claim.
This source only proves head-only M=N=t projective-frame for stated h arithmetic, plus that ordinary family; does not prove true all h or nonzero free-strip residuals. Prior arbitrary-h bounded chart could consume this when applicable, but not automatic general.

## 7. Relationship to GM-MDS and exact obstruction (no theorem misapplication)

This kernel-polynomial formulation related to generic GM-MDS and higher-order MDS intersections. Primary reference Brakensiek–Dhar–Gopi, "Generalized GM-MDS: Polynomial Codes are Higher Order MDS", arXiv:2310.12888, and generic Reed-Solomon higher-order work arXiv:2206.05256. Generic DISTINCT INDEPENDENT polynomial evaluation points / generic columns conditions do not immediately apply to product-grid roots λ_i/λ_j with many forced shared parameters. Our actual reciprocal proof establishes G_i determinant independently and DOES NOT invoke generic GM-MDS on those constrained roots. For arbitrary h or additional free rows/cols one can reduce frame conormal to overlaps of polynomials F_i times degree<residual f, with F_i root sets rows/cols of product-grid points and common constraints; full independence is the precise open target, not a proved theorem from generic GM-MDS. 
Purely symbolic proof; no finite tensor inputs or prior replay. Independent mathematical review requested (physical frame conormal, Lagrange weights, reciprocal palindromic direct sum, exact coefficient monotonicity, common actual slab). No case of AOP outside stated scope, no Lean proof.
