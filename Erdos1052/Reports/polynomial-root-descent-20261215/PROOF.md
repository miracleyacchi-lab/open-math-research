# Polynomial root-profile elimination and independently synchronized groups
2026-12-15 JST. Continuation of root-residue-descent-20261215 for actual odd-a assigned H2. Effective upper bound on X for varying terminal residue profiles with fixed relation complexities and bounded residual budgets. Applies to nonsynchronized and branching upper parts, arbitrary word lengths, independent groups and different congruence certificates at 2 and 5. No global bound on these complexities or budgets; not an unconditional absolute X bound or a Lean proof.

## 1. Setting and main abstract relation theorem
Use previous H2 notation: n=2^a 5^e prod p, a odd, e=4 mod8, ordinary primes distinct outside 2,5, root products exactly 2^a+1 and (5^e+1)/2. The total heights and five-charges of all ordinary rows are a,e. X<=e and 5^X<2^(Y+1)<=2^(a+1), hence X<=a (integer; ln2/ln5<1). These identities are inherited from odd-transfer-coloring and root-residue-descent.

Suppose, for an actual solution, integer polynomials R_2(U,V),R_5(U,V) satisfy
  R_2(2^a+1,5^e+1)==0 (mod 2^h),
  R_5(2^a+1,5^e+1)==0 (mod 5^w),                         (1)
where 0<=h<=a, 0<=w<=e. The two polynomials need not agree and may depend on different subsets of source roots and different congruence witnesses. Require only the univariate polynomials
  P(T)=R_2(1,T+1), Q(T)=R_5(T+1,1)                         (2)
to be nonzero as polynomials (not necessarily at every positive integer).
Set the exact integer constants
  d=max(1,deg P,deg Q),
  B=max(2, maximum absolute coefficients of P and Q),
  H=2 bitlength(2B)+2,
  K=1200 d^2 (35d)^6 5^d H + bitlength(B),
  E0=bitlength(B+1).
If P(5^e)=0 or Q(2^a)=0, then X<=E0. Otherwise
  h<=K ln(3e), w<=K ln(3a).                               (3)
In particular, given nonnegative H0,W0 and C>=1 such that
  a<=H0+C h, e<=W0+C w,                                   (4)
put A=H0+W0+3+C K. Then
  BOX: X <= max(E0,9 A^2).                                (5)
In the nonzero-evaluation case max(a,e,X)<=9 A^2. In the zero-evaluation case (5) bounds X only, not necessarily both a and e. The theorem is uniform for arbitrary h,w,a,e, no assumption on period or length, and no need for a common residue across actual roots. In fact only the two specialization polynomials in (2), not full bivariate complexity, affect K.

## 2. Exact proof
Reduce R_2 modulo 2^h using h<=a; reduce R_5 modulo 5^w using w<=e. This gives 2^h|P(5^e) and 5^w|Q(2^a). If a nonzero integer polynomial of degree at least 1 has coefficients bounded by B and a root t, Cauchy's root bound is |t|<=1+B, since its leading coefficient has absolute value >=1. One elementary proof uses |a_d||t|^d<=B sum_{i<d}|t|^i and divides by |t|^d for |t|>B+1. A nonzero constant has no root. Thus if P(5^e)=0, 5^e<=B+1 and e<=E0; similarly Q(2^a)=0 implies a<=E0. X<=min(a,e) gives the first assertion.

For a nonzero polynomial S of degree k<=d and coefficient bound B, every algebraic root alpha has degree <=k and height h_alg(alpha)<=2 ln(2B)<H. Indeed every conjugate has modulus <=B+1 and its primitive irreducible polynomial over Z divides S up to content by Gauss's lemma, so its positive leading coefficient is <=B; the absolute logarithmic height formula gives <=ln B+ln(B+1). This uses no splitting-field degree bound. Factor S over an algebraic closure of Q_p with multiplicity. Each root is either zero (valuation of q^n-alpha zero for q!=p), nonunit (valuation min(0,v_p(alpha))<=0), or a nonzero unit. For a unit root alpha, if S(q^n)!=0, apply the two-base p-adic logarithmic estimate to q^n alpha^(-1)-1, with q=5 at p=2 or q=2 at p=5. Use number field Q(alpha), degree <=d, H_1=2 and H_2=H, exponent bound max(n,3). By Yu as in Lemma 3.1 and equation (3.5) of the cited paper, after division by ramification index, the bound is at most
  19 (20 sqrt(3) d)^6 * 5^d/(ln 2)^2 *
            ln(exp(5)*2d) * 2H * ln(3n)
  <=1064 d(35d)^6 5^d H ln(3n).
This is the same elementary upward rounding as in root-residue-descent; use ln2>1/2, 20sqrt(3)<35, ln(exp(5)*2d)<=7d. Multiplicity and summing over <=d roots gives <=1200 d^2(35d)^6 5^d H ln(3n). The leading coefficient contributes at most bitlength B, also dominated by bitlength(B) ln(3n) for n>=1. Nonzero constants are covered by that term alone. Thus (3) holds. Let Z=max(a,e,3); (3),(4) imply Z<=A(1+ln(3Z))<=3A sqrt(Z), proving (5) in the nonzero case. All estimates use the normalized valuation v_p(p)=1.

A quantitative moving-profile obstruction: still in the nonzero case, Z<=H0+W0+3+C K ln(3Z). Thus if H0+W0+3<=Z/2, then
  C K >= Z/[2 ln(3Z)].                                   (6)
In particular for bounded d, K=O_d(1+log B) and (6) forces C(1+log B)=Omega_d(Z/ln Z). This also excludes families with varying degree d and coefficients if C*d^2*(35d)^6*5^d*(1+log B)=o(Z/ln Z). Zero-evaluation exceptional families satisfy X<=bitlength(B+1), so if log B=o(X) their large members are not exceptional. Neither condition is asserted for every H2.

## 3. Construct relations by eliminating an arbitrary polynomial residue profile
For modulus m (either 2^h or 5^w), suppose there is a single integer parameter z and nonconstant F,G in Z[T] such that
  2^a+1==F(z) (mod m), 5^e+1==G(z) (mod m).
The polynomials can be entirely different at 2 and 5, as can the unknown integers z. Take
  R(U,V)=Res_T(F(T)-U,G(T)-V).
The resultant is an integer polynomial in U,V. The Sylvester determinant and its adjugate give polynomial Bezout identity Res=A(T)(F(T)-U)+B(T)(G(T)-V) over Z[U,V,T], so (1) holds even for nonunit leading coefficients, deg drops after reduction, and composite modulus. Equivalently evaluate the identity before reduction. No field division in the actual congruence is required.

R(1,V) is a nonzero polynomial of degree deg F: if alpha_i are roots with multiplicity of F(T)-1, its product formula is
  lc(F)^(deg G) prod_i (G(alpha_i)-V).
Similarly R(U,1) up to sign has degree deg G. Thus the specializations in (2) are genuinely nonzero, with finite exceptional exponents handled by Section 2. There is no need for the protected-root mod3 nonvanishing test of the preceding report. The resultant identities are valid for arbitrary positive integer coefficients and exponents, not just linear maps. One can compute the univariate P,Q directly by resultant with one source set equal to 1, rather than form the full R.

This includes any profile in which the selected root labels r_i have residues f_i(z), the selected five root labels s_j have residues g_j(z), and the other source root products are D_B,D_F. Take F=D_B prod_i f_i, G=2D_F prod_j g_j, provided both are nonconstant. The f_i,g_j can have unrelated degrees, constant shifts, slopes, signs, or coefficients. Previous all-roots-congruent theorem was the special case f_i=g_j=T. The earlier protected-root nonvanishing and sharper K remain useful in that special case.

## 4. Arbitrary branching above distinct terminal chains
Expose a finite upper part of each selected complete tree, leaving unresolved child holes at any downward-closed frontier of that exposed upper part (i.e. all rows above the holes toward the root are exposed). At a hole j, suppose the actual label has residue f_j(z) mod m for a fixed integer polynomial f_j. At each exposed row replace its label by the polynomial
  2^u5^v prod_{children} f_child(T)-1
where completed fixed subtrees contribute their actual root labels as constants. By induction on the finite top trees, evaluation at z gives the true root residues. Products of resulting root polynomials supply F,G of Section 3. Arbitrary branch degrees and unequal exposed shapes are permitted. If a row multiplier vanishes modulo m the polynomial relation is still valid; choose profiles nonconstant as integer polynomials and use the nonzero specialization theorem regardless of coefficient valuations.

For the concrete all-size family, start from any fixed finite lower forest, extend r distinct active roots by the same completely arbitrary unary word of slope M=2^h5^w and translation -V, and then use arbitrary *fixed* upper forests with unrelated branching/multiplier patterns, possibly combining several of the r endpoints into one actual source root. The endpoints satisfy M p_i-V == -V (mod M); assign variable z=-V to their holes. Use the exposed upper forests to compute F,G with fixed coefficients, including the fixed components D_B,D_F. Require at least one nonconstant root polynomial per source (e.g. at least one extended endpoint in each color). No assumption that terminal source roots themselves agree mod M, nor that their top words coincide. Both exponent budgets have the form a=H0+r h, e=W0+r w, fixed outside the arbitrary middle words, so (5) with C=r gives a uniform transfer cap. The same applies to chains with different slopes divisible by M, different translations admitting given polynomial profiles, and bounded residual budgets as in (4). In particular one may prescribe different polynomial profiles at the two primes. This strictly extends the equal terminal root congruence criterion: different final offsets or nonisomorphic branch structures can have residues that never agree even modulo 4, while the resultant always exists.

Illustration only (not an asserted actual solution): D_B=3, D_F=313, binary selected root residue z+2 and five selected root residue z. Then F=3(T+2), G=626T. A relation is R(U,V)=626(U-6)-3V; P(T)=-3T-3133, Q(T)=626T-3133. If z=1 mod8 the binary and five roots differ modulo4. Yet both specialization polynomials are linear and nonzero; hence the bound applies. Other fixed shapes can be treated exactly by the checker.

For that illustration, and indeed for any fixed integer shift delta in place of 2, a sharper elementary test is available. With only one selected root per source and complements 3,313, suppose p_B-p_F==delta mod 2^h. Multiplication by the odd number 939 gives
  313(2^a+1)-3(5^e+1)/2-939 delta ==0 mod 2^h.
Since a>=4 in the actual H2 stratum (a is odd and the prior X>=33 forces a>=Y), and e=4 mod8, we have (5^e+1)/2==9 mod16. The left side is 14-11 delta mod16. Therefore either h<=3, or delta==10 mod16. In particular delta=2 always has h<=3 (the valuation is exactly 3). If the dyadic budget satisfies a<=H0+C h, this immediately gives X<=a<=H0+3C for all delta not 10 mod16, without logarithmic forms and without any five-adic or common-word requirement. This is an all-size exclusion of long dyadic common congruences with most fixed shifts; the exceptional offsets are precisely those not excluded by this mod16 test. It is not an existence claim for these roots, nor an unconditional bound in general.


## 5. Multiple independent residue groups: lower-degree relations even without a common parameter
The relation criterion is not restricted to one-variable elimination. Partition selected source roots into any number J of groups, with unknown residues z_j independent (and no relation between different groups). Suppose for group j the selected binary and five roots all have residue z_j (mod m), with positive counts b_j,c_j in a fixed ratio r:s of coprime positive integers: s b_j=r c_j for every j. More generally each root residue may be a fixed integer multiple of z_j to a nonnegative integer power; replace b_j,c_j by sums of the exponents and absorb all multiplicative coefficients in D_B,D_F (or in the full complementary constants). Let A_B,A_F be the resulting nonzero integer constants for the two source numerators, so that
  2^a+1==A_B prod_j z_j^b_j, 5^e+1==A_F prod_j z_j^c_j (mod m).
Then, without any division or invertibility hypothesis,
  A_F^r (2^a+1)^s == A_B^s (5^e+1)^r (mod m).
Use R(U,V)=A_F^r U^s - A_B^s V^r. Its specialization polynomials have degrees r,s and are nonzero. The valuation constant depends on r,s and coefficients, not the number of independent groups. This contrasts with the all-roots-congruent construction using total counts. E.g. for any number of pairs with arbitrary pair-specific residues, one binary and one five root per pair, take r=s=1. The pairings may differ at 2 and 5, with no requirement of jointly paired roots over 2^h5^w. In the equal-count case this is just equality of the two selected root products modulo m, with the fixed complements restoring the actual numerators. The congruence method works even if the individual roots have no affine dependence as integers and no common multiplier word.

For a forest in which each group has an independent arbitrary middle multiplier word, if all middle slopes are multiples of 2^h5^w and leftover exponent budgets meet (4), this supplies an effective conditional X cap. For groups with varying r,s, coefficients or C, necessary condition (6) measures the minimum complexity growth. If the complements and ratio r:s stay fixed and all residual budgets are o(Z), then the number C of participating chains (when C is the coefficient in (4)) cannot be o(Z/ln Z) along nonzero-evaluation unbounded families. The zero-evaluation cases have bounded X for those fixed complements. This new lower bound on needed unsynchronized resources does not constrain arbitrary families whose common modulus is too small to meet (4). There is no implication that the actual roots can always be divided into proportional groups.

## 6. An unconditional root-spread inequality (no congruence hypothesis)
For any actual two nonempty selected root sets, keep D_B,D_F as the unselected products and set b,c to their counts, D=max(b,c). Let z be their least root, delta_i the offsets from z, and Delta=max(1,max delta_i), i.e. essentially their diameter. Then exactly, not merely modulo a prime power,
  2^a+1=F(z), 5^e+1=G(z),
  F(T)=D_B prod_binary(T+delta_i),
  G(T)=2D_F prod_five(T+delta_i).
The resultant relation holds identically at the source numerators. Thus take h=a,w=e, C=1,H0=W0=0 regardless of the forest charges, branch shapes or synchronization. The coefficient bounds in the two specializations can be estimated directly:
  B_*=(2D)! [(D_B+2D_F+3)(1+Delta)^D]^(2D).
Indeed each entry of the specialized Sylvester matrix has coefficient L1-norm in its remaining variable <=(D_B+2D_F+3)(1+Delta)^D, by the product L1-norm bound. The determinant size b+c<=2D and triangle inequality for all its permutation terms give B_* for every coefficient. In particular B<=B_*, d=D. Put E_* = bitlength(B_*+1), C_D=7200 D^2(35D)^6 5^D+1. Then H<=6 E_* and K<=C_D E_*. When either specialized evaluation vanishes, X<=E_*. Otherwise Z=max(a,e,3)=max(a,e) in the actual stratum satisfies Z<=K ln(3Z), so using monotonicity of t/ln(3t) for t>=1 and Z>=X gives the following necessary inequality in ALL cases:
  BOX: E_* >= X/[C_D ln(3X)].                           (7)
This is an unconditional relation involving actual root spread, not an unconditional absolute upper bound on X. In the H2 stratum one can take D_B=3,D_F=313 and all other roots on both sides; both selected sets are nonempty for X>=33. In particular with bounded numbers of source roots, (7) implies log(1+Delta)=Omega_D(X/ln X) along any hypothetical unbounded-X family. Thus no such family can have all its nonfixed source roots contained in intervals of subexponential diameter exp(o(X/ln X)), even if the centers of those intervals grow arbitrarily fast, and without any relation between the multiplier words. This additional necessary restriction is distinct from a bound assuming the terminals share a congruence: the exact affine profiles here are manufactured from actual offsets, and the lower bound is paid for by their sizes. General source root sets may have exponential or larger diameter; (7) does not exclude them. With bounded D and Delta it gives an effective cap from (5) with A=3+C_D E_*; no assumption on the exponents other than the H2 stratum.

### 6.1 Sharper real-logarithmic separation: genuinely exponential spread
In the actual odd-a stratum with protected 3 unselected, 3|D_B and 3 does not divide D_F. In this same setting one can replace (7) for the diameter by a stronger estimate using Matveev, rather than the general-purpose p-adic relation bounds. Let
  D=max(b,c), L=bc+2(b+c), C0=max(D_B,2D_F),
  k=10^12[1+b bitlength(2D_F)+c bitlength(D_B)],
  A0=ln C0+D ln(4L)+D k(1+ln(D+1)).
With Z=max(a,e,3)=max(a,e), define
  U=(2D_F)^b 2^(ac)/(D_B^c 5^(eb)).
This is not 1 by v3. Since each selected root is between z and z+Delta, the identity
  (2D_F)^b(2^a+1)^c/[D_B^c(5^e+1)^b]
      = (prod_binary p)^c/(prod_five p)^b
gives absolute logarithm at most bc ln(1+Delta/z). Removing the two source corrections changes its logarithm by at most c 2^(-a)+b 5^(-e). The source products are >=z^b,z^c and D_B,2D_F>=1, so 2^(-a),5^(-e)<=2/z. Since Delta>=1 and ln(1+t)<=t,
  |ln U| <= L Delta/z.                                   (8)
Matveev's positive rational product estimate (Theorem 3 of Bravo-Herrera 2020, cited below), with three bases 2,5,(2D_F)^b/D_B^c, exponent bound B=D Z+1, degree one, and height bounds 1,2,k/10^12, yields
  |U-1| > exp(-k(1+ln(D Z+1))).
Indeed 1.4*30^6*3^4.5*2<10^12. If |ln U|<=1 then |U-1|<=3|ln U| by the mean-value theorem, and if larger than 1 the following lower bound is automatic. Thus
  Delta/z > 1/[3L exp(k)(D Z+1)^k].                      (9)
Both actual source powers are bounded by C0(z+Delta)^D, so Z ln2<=ln C0+D ln(z+Delta). By (9), z+Delta<=4L exp(k)(D Z+1)^k Delta. Using ln2>1/2 and D Z+1<=(D+1)Z gives
  Z/2 <= A0 + D k ln Z + D ln Delta.                      (10)
If Z>=8A0 and Z>=(8 D k)^2, then A0<=Z/8 and D k ln Z<=D k sqrt Z<=Z/8. Hence
  BOX: Z <= max(8 A0,(8 D k)^2,4D ln Delta).             (11)
More explicitly, above the first two thresholds Delta>=exp(Z/(4D))>=exp(X/(4D)). This improves the earlier necessary condition (7) in the actual H2 setting with bounded counts and complement products. It is unconditional as a relation between ACTUAL exponent and root spread, no common-word or root-congruence hypothesis. In particular for bounded b,c and D_B=3,D_F=313, all large-X families require diameter exponential in max(a,e), not just X/ln X. The result remains insufficient to cap X for arbitrary forests since their terminal root spread can itself be exponential, counts can increase, and no independent upper bound on these quantities has been proved. More generally (8) and the Matveev lower bound control the separation of the two source geometric means, even if the other roots are not clustered. All constants may be enormous; (11) is an exact theoretical bound, not a claim of practical computation.

## 7. Scope, verification, sources
The main advance is the polynomial relation criterion, exact treatment of zero specialization values, and the two different independent grouping/profile constructions. This does not derive an absolute bound for all ordinary forests: their degree/height, complement products, residual budgets and number of independent chains may all grow, or no usable relation with large modulus may exist. No unconditional boundedness of X or odd a, no full H2 closure, no Lean or novelty-priority audit. Finite controls check Sylvester resultant algebra by independent determinant calculation, residue substitution through branched trees, exceptional specialization bounds and independent group elimination. They do not prove the external valuation theorem and are not actual UPN searches.

Sources:
- Assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Previous common terminal residue bound https://github.com/miracleyacchi-lab/open-math-research/tree/f365461f461b6ee9371d49c8a32fa70b0e8183e0/Erdos1052/Reports/root-residue-descent-20261215
- Source identities and protected roots https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Yu logarithmic-form estimate, Lemma 3.1, Additive Diophantine Equations with Binary Recurrences, S-Units and Several Factorials, Results in Mathematics (2023), https://link.springer.com/article/10.1007/s00025-023-01871-0 (3.1),(3.5).
- Real logarithmic-form estimate: Matveev rational positive-product theorem as stated in Bravo-Herrera, Mathematica Bohemica 145 (2020), Theorem 3, https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf
