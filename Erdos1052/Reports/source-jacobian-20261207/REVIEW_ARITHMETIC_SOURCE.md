# Independent source-side review of the polynomial arithmetic manuscript

2026-12-07. Reviewer: `/root/source_obstruction`.

Reviewed file: `/workspace/scratch/82fca10a0566/next_polynomial_arithmetic.md`.

Reviewed SHA-256: `4232383c6960376d015a90d1205c6d47398be005480ecd975c372629dd8489aa`.

## Verdict and scope

**Pass for Lemma 1, Theorems 2 and 3, the edge-resultant formulas, the separate norm inequalities, and the stated limitations of the artificial construction.** The proof keeps the genuine prime and unique-supply hypotheses where required and does not turn the artificial polynomials into H2 forests.

The current version correctly states `F_109(1)=−6` and presents the two norm upper bounds separately. The earlier value `−11` arose in this reviewer's preliminary message; the displayed polynomial was correct, and the numerical evaluation has now been corrected in the reviewed manuscript. That correction does not affect the countercontrol's purpose.

No upper bound on either source exponent follows from the proved statements. The manuscript does not claim one. Its conditional replacement inside a hypothetical actual balance is not presented as an unbounded family satisfying all full-source summaries, and it is not used as a general impossibility theorem for such methods.

## 1. Five-variable root bound and irreducibility

For `H_p(U)=P_p(2,U)`, the complete row recursion is

\[
H_p(U)=2^{h_p}U^{w_p}\prod_qH_q(U)-1.
\]

For every complex `u` with `|u|≥1`, induction gives `|H_q(u)|≥1` for each child. Since `h_p≥1`, the reverse triangle inequality gives `|H_p(u)|≥2−1=1`. The induction also covers constant pure subtrees, whose values are actual positive primes. It excludes zeros on the boundary, so the root disk is strictly `|u|<1`.

Specialization at `Z=2` preserves the degree `W_p`: the highest-degree coefficient is a positive product, and a final subtraction of 1 cannot cancel a positive-degree top term. Pure subtrees have degree zero and specialize to positive constants.

Every nonconstant integer factor `A` of `H_p` has all its roots in that unit disk, hence

\[
|A(5)|=|\operatorname{lc}A|\prod|5-\beta|>4^{\deg A}>1.
\]

Because `H_p(5)=p` is prime, two nonconstant factors are impossible. The content argument is also necessary and correct: a nonunit content would have absolute value `p`, leaving a positive-degree integer factor whose value at 5 has absolute value 1, contradicting the same inequality. Thus `H_p` is primitive and irreducible when `W_p>0`. No such assertion is made for the constant case `W_p=0`.

## 2. Two-variable irreducibility and the two multiplicities

The proof distinguishes the polynomial multiplicity `κ_p` in `Q[Z,U]` from the specialized multiplicity `k_p` after `U=5`. This distinction is essential.

Factor `P_p` into irreducible integer polynomials. Its highest-`U` coefficient remains nonzero at `Z=2`. Therefore no positive-`U`-degree factor loses its `U` degree under that specialization. The irreducibility and primitivity of `H_p` then allow exactly one such factor, occurring once. All remaining factors depend only on `Z`, and their product `A(Z)` has `A(2)=±1`.

All roots of `A` are roots of `F_p` and inherit the strict `ρ<3/2` disk. After removing the full power of `Z−1`, a nonconstant remaining integer factor `B` would satisfy

\[
|B(2)|>|B(1)|\ge1,
\]

contrary to `B(2)=±1`. Hence `A` consists only of a unit and powers of `Z−1`. This proves Theorem 2. When `W_p=0`, the one-variable irreducible core remains irreducible after adjoining the independent variable `U`.

The pairwise-coprimality argument is valid. The cores have constant `Z` coefficient `±1`, so rational associates can differ only by a sign; evaluation at `(2,5)` is a positive prime. Distinct prime labels therefore cannot give associates.

For the local chain control, direct recursion gives

\[
P(Z,U)=UZ^{12}-Z^8-Z^7-Z^6-Z^3-1,
\]

with `P(1,U)=U−5`, `∂_ZP(1,5)=36`, and `P(2,U)=4096U−457`. Thus `κ=0` and `k=1` exactly as stated. The five listed labels `79,157,313,2503,20023` were also checked independently by full trial division; all are prime. Their displayed complete rows are correct. The control remains a local tree, not a completed H2 source pair.

## 3. Genuine parent-child resultant identities

If `q` is a child of `p`, every zero `α` of `G_q` is a zero of the actual child polynomial `F_q`. The parent recursion therefore gives `F_p(α)=−1`. With `d_q=deg G_q` and leading coefficient `5^{W_q}`,

\[
\operatorname{Res}(G_q,F_p)
=(-1)^{d_q}5^{W_qD_p}.
\]

Resultant multiplicativity and `Res(G_q,Z−1)=(-1)^{d_q}G_q(1)` yield the displayed absolute identity (4). All factors are nonzero integers, so the conclusion about prime divisors is justified. For a pure child, `W_q=0` and the resultant is a unit.

The stronger observation `|G_q(1)|=1` when the parent has `k_p>0` also follows directly, without an assumption that the child is pure: substituting `Z=1` in the parent row gives `5^{w_p}∏_qF_q(1)=1`. Hence `w_p=0`, every child value is `±1`, and no child has a specialized factor `Z−1`.

Over `Q(U)`, the same reasoning starts with leading coefficient `U^{W_q}`. If `κ_p>0`, the polynomial identity `U^{w_p}∏P_q(1,U)=1` forces `w_p=0` and each child specialization to be the constant `±1`. Thus the removed `Z−1` factors introduce only unit resultants, proving

\[
\operatorname{Res}_Z(R_q,R_p)=\pm U^{W_qD_p}.
\]

This identity is genuine row information. The artificial construction is not claimed to preserve it. Its exponent retains `D_p`; smooth support of the resultant does not itself bound that degree.

## 4. Nonzero norms and their surviving costs

The nonvanishing classification for binary-source norms is sound:

- If `W_p>0`, the primitive irreducible `G_p` has nonunit leading coefficient and cannot divide a monic integer cyclotomic polynomial.
- If the tree is pure and internal, a child real zero at or above 1 makes the parent's value equal to `−1` there; its positive leading coefficient then gives a parent zero strictly farther to the right. Hence an internal pure core has a real zero greater than 1 and is not cyclotomic.
- A pure leaf is `p=2^h−1` with `h` prime. Its order of 2 is `h`; binary-source divisibility forces that order to be even, leaving only `h=2,p=3`.

For the other binary-source roots, evaluation at 2 gives a common root modulo `p`, so the nonzero integer resultant is divisible by `p`. The two upper bounds in the current manuscript follow separately from

\[
|\alpha^a+1|\le2\max(1,|\alpha|)^a
\quad\text{and}\quad
|\alpha^a+1|<1+\rho^a.
\]

No comparison between the two upper bounds is needed or asserted.

The five-source norm is nonzero because `H_p` has all roots strictly inside the unit disk whereas the roots of `U^e+1` lie on the unit circle. The bound `|Res(H_p,U^e+1)|<2^{W_p}L_p^e` is correct. The leading coefficient contains the actual prime values of pure off-ancestor components; replacing it by a pure power of 2 as an equality would be wrong. The manuscript retains those values and uses only the valid upper bound `L_p≤2^{D_p}`.

All these inequalities retain moving degree, charge, leading-coefficient, or Mahler-measure terms. None is silently treated as fixed.

## 5. Binary-completion construction, including D=2

Assume `C=5^W≥5`, `D≥2`, and `C2^{D−1}<p<C2^D`. Then

\[
S=C2^D-p=c2^{D-1}+R
\]

has `0≤c≤C−1`. Since `p` is odd and `2^{D−1}` is even, `R` is odd and positive. Its binary digits therefore have `b_0=1` and use only powers through `D−2`. The polynomial

\[
Q=CZ^D-cZ^{D-1}-\sum_{j=0}^{D-2}b_jZ^j
\]

has exactly the claimed degree, leading coefficient, constant `−1`, and value `p` at 2.

At the boundary `D=2`, one necessarily has `R=1`, so the construction is simply `Q=CZ²−cZ−1`. There is no missing empty binary expansion or overlap between the leading, next-leading, and constant terms.

For `r≥7/5`, the lower bound in the manuscript is

\[
|Q(z)|\ge
r^{D-1}\left(C(r-1)+1-\frac1{r-1}\right)
+\frac1{r-1}.
\]

The bracket is increasing in `r>1` and is at least `1/2` at `r=7/5,C=5`. This excludes every zero on or outside that circle, for `D=2` as well as all higher degrees. The comparison `7/5<ρ` follows from `98/125<1` in the defining monotone equation for `ρ`.

The prime-core irreducibility proof applies without monicity: after removing the full factor `Z−1`, the constant term is `±1`, so the quotient is primitive, its value at 1 is nonzero, and its value at 2 is prime. Every nonconstant integer factor has absolute value greater than 1 at 2. Distinct prime values then give pairwise coprime cores.

If `Q(1)=0`, the identity `c+∑b_j=C` gives

\[
Q'(1)=c+\sum_j(D-j)b_j>0.
\]

Thus the multiplicity is exactly one, as claimed, and the irreducible-core degrees are unbounded whenever `D` is unbounded.

## 6. Full-source replacement and the direct-charge limitation

For a genuine complete tree in exact (E),

\[
1<F(T_p)=\frac{2^{D_p}5^{W_p}}p<2.
\]

Thus a charged tree of degree at least 2 meets the construction's numerical interval. A degree-one charged tree has only one vertex and is the separately handled linear polynomial `5^{W_p}Z−1`.

Replacing source-root polynomials while keeping each `p,D_p,W_p` preserves the source values at 2, total degrees, and leading five-powers. It does not enforce the recursive polynomial row equalities or parent-child resultants. Replacing nested vertices separately does not fix that omission.

The corrected 109 control makes this limitation explicit:

\[
F_{109}=5Z^5-5Z^3-5Z-1,\qquad F_{109}(1)=-6,
\]

whereas

\[
Q_{109}=5Z^5-3Z^4-Z-1,\qquad Q_{109}(1)=0.
\]

Both have prime value 109, degree 5, leading coefficient 5, and constant `−1`, but only the true polynomial has the directly charged row signature. This also explains why “prime-core irreducible” must not be changed to “the entire artificial polynomial is irreducible whenever the original root was directly charged.” The manuscript now makes that distinction correctly.

The unbounded-degree example at fixed `C=5` uses only arbitrary primes `p>10` and is valid. The Fermat-number variant retains a single root's source divisibility and order; it explicitly does not retain full source completion, all H2 exponent filters, or a genuine forest. No unbounded family satisfying all full-source numerical data has been constructed. The final scope paragraph correctly avoids a general no-go claim about every proof from such data.

## 7. Derivative and entropy bounds for the artificial polynomial

Subtracting `Dp` from `2Q'(2)` gives exactly the positive numerator in (11). The complete geometric sum is

\[
\sum_{j=0}^{D-2}(D-j)2^j=3\cdot2^{D-1}-D-2.
\]

Together with `c≤C−1` and `p>C2^{D−1}`, it proves

\[
0<\varepsilon_Q<1+2/C\le7/5.
\]

This is a single-root bound. Multiplying it by an unbounded number of roots would lose uniformity, and the manuscript does not claim otherwise.

The nested-sum representation of `N−s` counts each digit `b_j2^j` exactly `D−1−j` times. Each inner sum is bounded by both `s` and the stated geometric scale. The two cases `s≥2^{D−1}` and `s<2^{D−1}` give the safe logarithmic estimate (13). Its constants are not claimed sharp.

The sparse pattern `s=2^{D−k}+1`, with `2≤k≤D−1`, has numerator `k2^{D−k}+D`. It does defeat a universal algebraic bound `N≤K s+O(D)` by taking `k>K` and then sufficiently large `D`. The manuscript explicitly does not assume the corresponding odd integer evaluations are prime. Similarly, bounded total `∑δ` does not bound the entropy expression `∑δ log(1/δ)`; this is an algebraic limitation, not an existence theorem for a prime family.

## 8. Pairwise unit-resultant control

For distinct primes `ℓ,m`, the polynomials `Φ_ℓ` are irreducible by Eisenstein after the shift `Z↦Z+1`. Their roots are on the unit circle, their degrees are unbounded, and

\[
\prod_{\zeta^\ell=1,\ \zeta\ne1}
\frac{\zeta^m-1}{\zeta-1}=1
\]

because exponentiation by `m` permutes the nontrivial `ℓ`th roots. This proves the stated unit resultant. The example is correctly separated from the prime-value construction; it does not assert simultaneous prime values at 2 or full-source realizability.

## Final assessment

The genuine new factorization conclusions and edge identities are rigorous structural restrictions. The artificial construction is also rigorous within its deliberately narrower scope. Neither is a proof of H2, and neither is represented as one in the reviewed version.

This review checked the paper arguments independently. The short trial-division check of the local chain only validates that explicit control; it is not used as proof of any universal claim. No new formal-kernel verification is claimed.
