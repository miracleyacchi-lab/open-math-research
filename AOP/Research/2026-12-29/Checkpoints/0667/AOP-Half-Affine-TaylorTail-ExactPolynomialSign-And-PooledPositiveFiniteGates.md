# Exact Taylor coefficient tail sign and independent positive grouped alternatives, V12

30 December 2026. Pure exact rational arithmetic improvement to V11 candidate compiler. It does not prove a numerical global B_a independently; underlying source gates and branch completeness still require all literal mathematical dependencies.

## 1. Monotone exact shifted-coefficient sufficient threshold

For a rational polynomial p(X)=sum_i p_i X^i with positive leading coefficient, define c_j(M)=sum_(i>=j) binomial(i,j) p_i M^(i-j), the coefficients of p(M+Y). Each c_j has positive leading coefficient (or is positive constant for the top index). Thus for all sufficiently large positive integers M all c_j are positive. The sufficient predicate c_j(M)>=0 for every j and c_0(M)>0 in the strict case is monotone under M -> M+t, t>=0: every coefficient of p(M+t+Y) is a nonnegative integral binomial combination of the c_j(M) times powers of t; constant preserves strictness. Binary search after doubling therefore finds the least positive integer M satisfying this sufficient test, not necessarily the least true positivity threshold. Exact rational arithmetic, no approximation or root numerical search. For identically zero and non-strict p use 1; reject negative leading or identically zero strict. Then p(X)>=0 for every real X>=M (strict if requested). This replaces Cauchy's absolute root bound for all the half finite inequalities, and for excluding a false floor use -Delta strictly positive or -(Dtan-Delta) nonnegative respectively. All source inequalities and their sign strictness unchanged; ratios and nonlinear square inequalities remain separately certified.

## 2. Independently selectable positive f branch

For n>=3, A>=n+1, f>0 and e0=d0>=2, keep the common parent K>Af and exact Delta>=0, Dtan>Delta gates. Let C=g+f,F=(n+1)P,R=A-n>=1,p=floor(e0/2),eps=e0 mod2. The independently accepted generalized actual bundle source AOP-HalfDensity-PositiveF-TwoExtra-PureSpare-BundlePooling-GeneralAAtLeastNPlus1.md gives pair groups of integer capacity floor[(2E-3(R-1))/(C+F)] and min HminP=max(4,ceil(C/[R(n+1)])); singleton if eps=1 has capacity floor[E/(C+F)] and min HminS=max(2,ceil(C/[R(n+1)])).
It suffices that
 h>=p HminP+eps HminS,
 2E>=HminP(C+F)+3(R-1),
 E>=HminS(C+F) if eps=1,
 EF>=C(C+F),
 Delta>= (p+eps)(C+F)+3p(R-1).
The last inequality implies sum integer capacities >= h: since Delta=e0E-h(C+F), the total real capacity after subtracting 3p(R-1) exceeds h by at least p+eps, which pays all floor losses. Each individual capacity exceeds its own minimum. Thus bounded integer grouping is feasible exactly, and the actual source theorem applies on the common finite gates.

Try the older independent arrow branch and the grouped branch separately; restore all shared bounds and gate logs before testing each. Reject an alternative only on its non-eventual gate; rethrow other errors. Keep the smaller sufficient bound among valid alternatives, preserving its exact gate list. If neither works, fail closed. This is an OR of already proved sufficient branches, not an inference of actual rank from integer arithmetic alone.

## 3. Reproducibility and status

Standalone candidate: AOP-ThreeFactor-ExplicitCandidateB-Standalone-RationalCertificate-V12-TaylorTail-PooledPositive.js. Half-only exact module: AOP-Half-Affine-Finite-Gate-Exact-Rational-Compiler-V5-TaylorTail-AlternativePositive.js. It replaces the V4 preliminary module (which selected the old alternative first and would throw if it was eventually unavailable). V12 concatenates V5 and literal unchanged V11 rational interval compiler onward. Author smoke for one on-demand a=7 completed in 2.1 seconds; no tangent rank matrices or sweep. The scalar output remains dominated by integer descent, so no new numerical global threshold is proposed. Prior independent source-gate reviews but not root full code replay; all global outputs candidate only. Inherited strict rectangular upper theorem is PAPER-level, not Lean.