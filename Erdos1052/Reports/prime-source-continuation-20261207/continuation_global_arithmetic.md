# Source-group rank, nondegenerate unit relations, and a genuine forest coefficient criterion

2026-12-07 JST. Investigator `/root/global_arithmetic`. Starting checkout: `1762870128a1b99e1c045990fb5279046d46560a` of `miracleyacchi-lab/open-math-research`, at `/workspace/scratch/82fca10a0566/erdos-continuation`.

**Status.** No proof of the assigned H2, no new uniform bound on a, e, X, or forest complexity. This note supplies exact arithmetic obstructions to two proposed S-unit encodings and a structural identity that distinguishes actual forest polynomials from free polynomial countermodels. Its finite-rank equivalence must not be presented as a weaker sufficient hypothesis whose truth is already known. Its free polynomial family is not a unitary-perfect or H2 counterexample.

The original target, including both parities of e, is unchanged. Its positive exact balance is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,\tag{E}
\]

with distinct ordinary primes P outside {2,5}. The literal H2 further imposes e>=41 and its original exponent filters. All statements below specify when they concern genuine (E), arbitrary ordinary closures, or a weaker polynomial class.

## 1. Read scope and the fixed-rank theorem

I read the complete local sources:

- `Reports/source-completion-review-20261207/GLOBAL_SOURCES.md`.
- `Reports/nested-power-grammar-20261206/PROOF.md`.
- `Reports/h2-general-proof-audit-20261207/LITERATURE.md`.
- `Reports/reverse-charge-coefficient-20261206/PROOF.md`.
- `Research/2026-12-02/charged-core/README.md`.
- `Reports/nested-ray-monomial-20261206/PROOF.md`.

Targeted searches also compared unit-signature, projective-prime-units, signed-smooth-complexity, frontier-private-coordinates, aggregate-polynomial-root-mass, the zero-charge quotient report, and the research ledger. This is not a full archive reproof or an assertion of worldwide priority. The earlier charged-source *divisor* core is not the same object as the ancestor set used in Section 5.

The primary ESS paper was freshly opened and its introduction and Theorem 1.1 read:

J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807–836, DOI [10.2307/3062133](https://doi.org/10.2307/3062133), [author PDF](https://arxiv.org/pdf/math/0409604), [publisher record](https://annals.math.princeton.edu/2002/155-3/p04).

For a fixed equation a_1 x_1+...+a_n x_n=1 over characteristic zero and a subgroup Gamma of (K*)^n of finite rank r, the number of solutions with no nonempty vanishing left subsum is at most exp((6n)^(3n)(r+1)). Both n and r are retained. Printed p.810 explicitly distinguishes a scalar rank-r' group from its n-fold product, whose rank is nr'. The theorem controls the number of solutions in a fixed group and equation; it does not bound the union of one-solution problems in moving groups, nor the number of terms in all equations.

The following sections go beyond observing that a hypothesis is absent: they identify exact source-group rank and give an unbounded family of minimal relations even after repeated terms and degeneracy are removed.

## 2. Exact rank of the row abundance factors

For a finite set P of distinct ordinary primes put f_p=(p+1)/p. The elements

\[
2,\quad5,\quad\{f_p:p\in P\}
\]

are multiplicatively independent in Q_{>0}*. In particular their scalar multiplicative group has rank |P|+2.

**Proof.** Suppose 2^u5^v product f_p^(z_p)=1 with integral exponents and choose the largest p for which z_p!=0. All f_q with q<p have numerator and denominator smaller than p, so their p-adic valuations vanish. Terms with q>p have exponent zero. The p-adic valuation of f_p is -1. Taking v_p gives -z_p=0, a contradiction. After all z_p vanish, independence of 2 and 5 gives u=v=0. Equivalently, the matrix v_p(f_q), ordered by increasing p,q, is upper triangular with diagonal -1. □

If P is closed under all ordinary factors of every p+1, the equality of groups is stronger:

\[
\boxed{\langle2,5,f_p:p\in P\rangle
=\langle2,5,p:p\in P\rangle.}\tag{R1}
\]

Indeed f_p lies in the right group; conversely the complete row p+1=2^h5^w product_(q<p)q^(m_q), followed by induction on p, expresses p=(p+1)/f_p in the left group. This argument allows repeated children and collisions; it applies to the canonical closure before ordinary admissibility is known. The basis change is integral triangular with determinant ±1.

Consequently keeping every exact factor (p+1)/p in a scalar S-unit encoding does not reduce the ordinary-prime rank by telescoping. One can aggregate factors and use fewer coordinates, but then the common group containing those moving aggregate values must be justified separately.

## 3. Aggregating an entire source also has an exact rank obstruction

Define

\[
R_a=\frac{2^a+1}{5^{v_5(2^a+1)}}\quad(a\ge4),
\qquad S_e=\frac{5^e+1}{2}\quad(e\ge2).
\]

### 3.1 Source independence

For every finite set of distinct exponents A subset {4,5,...}, the R_a, a in A, are multiplicatively independent even modulo <2,5>. Thus

\[
\boxed{\operatorname{rank}\langle2,5,R_a:a\in A\rangle=2+|A|.}\tag{R2}
\]

Likewise the S_e for distinct e>=2 are independent modulo <2,5>.

**Proof.** For each a>=4, the Bang–Zsigmondy primitive-divisor theorem applied to 2^(2a)-1 provides a prime q with ord_q(2)=2a. The sole base-2 exception at exponent 6 is excluded by a>=4. This q divides 2^a+1, does not equal 2 or5, and divides no 2^b+1 with 0<b<a. The last assertion follows since q|2^b+1 would give 2a|2b, hence a|b. In any proposed finite multiplicative relation, choose the largest a carrying a nonzero exponent and take v_q. Only R_a contributes, contradicting that exponent being nonzero. Induction removes all terms. The same argument with base 5 and exponent 2e applies to S_e; for e>=2 neither primitive-divisor exception occurs, and its q is outside {2,5}. □

Primary source checked: G. D. Birkhoff and H. S. Vandiver, *On the Integral Divisors of a^n-b^n*, Annals of Mathematics 5 (1904), 173–180, [original journal scan](https://nonagon.org/ExLibris/sites/default/files/pdf/Integral-Divisors-Birkhoff-Vandiver-1904.pdf). Theorem V on printed p.177 was checked in text and page image; it gives the nontrivial primitive divisor for n>2 except 2^6-1. The earlier original is K. Zsigmondy, *Zur Theorie der Potenzreste* (1892), DOI [10.1007/BF01692444](https://doi.org/10.1007/BF01692444), [archived record](https://zenodo.org/records/2131326). Only Birkhoff–Vandiver's readable theorem is used here; metadata for the Zsigmondy record is not represented as a complete rereading of that German article.

The small exclusions are real: R_2=1 and 2^3+1=3^2, while 2^1+1=3. They are not silently included in (R2). These finitely many indices do not affect the finiteness equivalence below.

### 3.2 Consequence for the proposed route

For any family of exponents, there exists one common finite-rank scalar group containing all ordinary source parts R_a if and only if its set of exponents a is finite. For actual H2 solutions these source parts are the products of the distinct true binary roots; arbitrary exponent candidates can have repeated ordinary factors. One direction is immediate for a finite exponent set. The other follows from (R2), since an infinite exponent set contains arbitrarily large finite independent subsets.

Thus a proof that all complete binary-source products lie in a common fixed finite-rank group would already prove the required a-finiteness. It is not an automatic consequence of the fixed scalar multiplier group <2,5>.

In contrast, for each individual a one may always choose the moving group Gamma_a=<2,5,R_a>, of rank 3. A uniform ESS count for each such separate group does not bound the union over a. This is the distinction between a common group and a family of individually low-rank groups, not an assertion that every possible tuple encoding must have rank |P|+2.

### 3.3 An exact two-coordinate formulation

For a finite collection E of distinct exponent pairs (a,e), a>=4,e>=2, form the bipartite graph whose left vertices are its distinct a-values, right vertices its distinct e-values, and edges its pairs. Let c be the number of connected components and V the total vertex count. In

\[
(\mathbb Q_{>0}^*/\langle2,5\rangle)^2,
\]

the subgroup generated by the source pairs (R_a,S_e) has rank exactly V-c, hence at least the larger of the numbers of distinct a-values and e-values.

**Proof.** By the two independent source families, their first-coordinate and second-coordinate classes form separate independent bases. An edge has vector E_a+F_e. A vector in the kernel of the transpose incidence matrix assigns numbers alpha_a,beta_e with alpha_a+beta_e=0 on every edge. In each connected component these are one free common alpha and its negative beta. The kernel dimension is c, giving rank V-c. □

This does not assert scalar independence of the union of the two base families: a prime may divide a binary source and a five-source at different candidate pairs. Keeping two coordinates is essential.

## 4. Degeneracy and the signs do not automatically bound arity

The former rank-one geometric-sum example repeated a term. The following stronger free-polynomial control has no repeated numeric terms in its final relation.

For H>=4 put

\[
P_H(Z,U)=UZ^H-UZ-Z-Z^2-\sum_{k=4}^{H-1}Z^k+1.
\tag{P}
\]

It has deg_Z H, deg_U 1, leading Z-term UZ^H, constant term +1, and every U-term has positive Z-degree. Direct geometric summation gives

\[
\boxed{P_H(2,5)=2^{H+2}+1.}\tag{P1}
\]

Indeed 10+2+4+sum_(k=4)^(H-1)2^k=2^H. After source subtraction and cancellation of the two constant +1 terms, the corresponding zero sum is

\[
5\cdot2^H
=2^{H+2}+10+2+4+\sum_{k=4}^{H-1}2^k.
\tag{P2}
\]

All H+1 signed numeric terms are distinct positive {2,5}-units with sign attached. There is only one term on the left. Thus any zero subsum must contain it; omitting even one right term makes the right sum strictly smaller. Hence the full relation is a minimal nonempty zero sum. Its arity H+1 is unbounded despite five-degree1, bivariate coefficient magnitudes1, the binary source identity, and the own-degree/source-exponent difference Y=2. After U=5 the combined Z coefficient is -6; no bound1 on those specialized coefficients is claimed. If H=2 mod4, then a=H+2 is divisible by4 and v5(2^a+1)=0 also matches the c=0 phase X=1,Y=2.

The exact carry recurrence on P_H(Z,5)-Z^(H+2)-1 has t_0=0,t_1=-3,t_2=-2,t_3=-1, t_j=-1 through j=H-1, then t_H=2,t_(H+1)=1,t_(H+2)=0 (for H=4, the repeated interval consists only of t_3). Thus this family even has a fixed carry alphabet. A repeated carry state does not itself identify repeated affine contexts of genuine prime vertices.

### 4.1 This family fails a concrete forest condition

For even H, P_H is irreducible in Q[Z,U]. Write P_H=A_H(Z)U+B_H(Z), with A_H=Z(Z^(H-1)-1). B_H(0)=1, so a common root of A_H,B_H would have zeta^(H-1)=1. At zeta=1, B_H(1)=3-H!=0. At any other such root, geometric summation gives B_H(zeta)=1+zeta^3. If H is even, the order of zeta is odd, while zeta^3=-1 requires even order: impossible. Therefore gcd(A_H,B_H)=1. The polynomial is primitive and linear in U, so Gauss's lemma proves irreducibility.

Each actual rooted-tree polynomial has constant term -1, since its own dyadic exponent is positive. A nonconstant forest polynomial with constant term +1 must therefore have a positive even number of roots and factor into at least two nonconstant rooted-tree polynomials. For even H this contradicts the irreducibility just proved.

**Accordingly (P) is not even a recursive forest polynomial in that even-H subfamily.** It must not be passed off as an actual binary forest, a complete (E) family, or an H2 counterexample. It shows precisely that the listed degree, sign, source-evaluation, and nondegeneracy data omit a real structural constraint.

The earlier `source-completion-review-20261207/GRAMMAR.md` has a different, stronger control of the *recursive* formal source equations using composite integer labels. In that construction, raw signed term counts grow under multiplication by Q_n: if there are A positive and B negative indexed terms, the next counts are A+nB and B+nA. Both grow without bound. That observation does not show that every minimal zero block in that family grows; (P2) supplies the separate nondegenerate-arity control. Neither control retains the genuine-prime condition, and their conclusions must not be combined into an asserted genuine counterexample.

## 5. A structural theorem for the leading five-variable coefficient

This section concerns every genuine ordinary-prime forest, and in fact the exact recursive polynomial of any finite rooted forest with h_v>=1 and w_v>=0:

\[
P_v(Z,U)=U^{w_v}Z^{h_v}\prod_{q\in C(v)}P_q(Z,U)-1,
\qquad P_F=\prod_{r\text{ root}}P_r.
\]

Let W=sum_F w_v>0. Let A be the ancestor closure of all vertices with w_v>0, including those vertices. Every component of F\A is a complete pure subtree, possibly a whole pure root component. Write their ordinary pure polynomials as P_T(Z), and H(A)=sum_(v in A)h_v.

Then

\[
\boxed{[U^W]P_F(Z,U)
=Z^{H(A)}\prod_{T\text{ maximal component of }F\setminus A}P_T(Z).}\tag{L}
\]

**Proof.** In a subtree with positive total w, the U-degree is its total w; subtraction of1 does not affect its leading U-coefficient. At a vertex of A this coefficient is its Z^h times the product of the leading coefficients of charged child subtrees and the *complete* polynomial of every pure child subtree. Recursing through A, and multiplying the complete pure root components, gives (L). This does not omit any pure child factor. □

The root-propagation observation used in the prior aggregate-polynomial-root-mass argument has the following exact specialization. Every pure leaf polynomial Z^h-1 has a positive root at1 and none greater than1. Every internal pure subtree has a positive real root strictly greater than1: choose the largest positive real root among its child polynomials. The parent is -1 at that point and tends to +infinity on the positive real axis, so it has a still larger root. Induction starts from the leaves.

It follows from (L) that

\[
\boxed{[U^W]P_F\text{ has no positive real root greater than1}
\iff\text{ every component of }F\setminus A\text{ is a leaf}.}\tag{L1}
\]

In that case, writing L(Z)=[U^W]P_F, there is a precise vertex-count consequence:

\[
\boxed{|F|\le\operatorname{ord}_{Z=0}L
+\operatorname{ord}_{Z=1}L.}\tag{L2}
\]

Indeed ord_0 L=H(A)>=|A|, because every pure subtree polynomial has nonzero constant term. Under (L1), each outside component is one leaf and contributes Z^h-1, whose root at1 is simple. Therefore ord_1 L equals the number of outside vertices. This proves (L2). For genuine distinct prime labels, those outside leaf exponents h are distinct primes, since 2^h-1 is prime; that additional arithmetic is not needed for (L)-(L2).

A cyclotomic polynomial times a monomial has no positive real root >1, so it satisfies the hypothesis of (L1). The converse criterion (L1) is more precise than assuming all roots lie on the unit circle.

This is a structural criterion for checking proposed coefficient constraints. An H2-specific bound on the two multiplicities in (L2), *together with an H2-specific real-root exclusion*, would bound total vertices and permit established fixed-complexity finiteness results. The root-exclusion premise is already false for generic genuine exact-E solutions, as the next example proves. Thus it cannot be assumed from the single evaluated equation P_F(2,5)=(2^a+1)/5^c, from complete source supply, or from genuine primality alone. No H2-specific proof of it, and no source-derived multiplicity bounds, were obtained here.

### 5.1 An actual exact-E control excludes automatic real-root exclusion

This limitation can be seen with genuine primes and both complete sources, rather than only a free polynomial model. At (a,e)=(18,4), take

\[
D_2=\{3,7,11,13,19,37,109\},\qquad
D_5=\{79,157,313\}.
\]

The sources are 2^18+1=5*13*37*109 and 5^4+1=2*313. The complete ordinary rows are 3+1=2^2, 7+1=2^3, 11+1=2^2*3, 13+1=2*7, 19+1=2^2*5, 37+1=2*19, 109+1=2*5*11, 79+1=2^4*5, 157+1=2*79, 313+1=2*157. They prove (E) by cancellation with no repeated ordinary supplier.

On the binary side the charged ancestor set is {19,37,109}, with own height4 and total five charge2. The outside pure components are 13->7 and 11->3. Hence

\[
[U^2]P_{D_2}
=Z^4(Z^4-Z-1)(Z^4-Z^2-1).
\]

Both displayed pure factors are -1 at Z=1 and tend to positive infinity, so each has a positive real root greater than1. Thus the useful hypothesis in (L1) does not follow from the general exact equation (E), genuine primality, or unique supply alone. This is the known fifth unitary-perfect example, with e=4<41, so it does not disprove a possible *H2-specific* real-root exclusion. Obtaining such an exclusion would require an additional argument using the actual H2 restrictions; none was found here.

### Relation to previous work

The complete-forest antichain expansion and weighted reverse-coefficient bounds are inherited from `reverse-charge-coefficient-20261206`; its Section4 concerns omitted charge and a first-charged antichain, not the highest-U coefficient factorization (L). The packet/divisor charged-core report uses a different core and does not prove the coefficient real-root criterion. Positive real-root propagation is inherited from the polynomial mass argument; (L), the equivalence (L1), and the multiplicity count (L2) are the combination derived in this note. No literature-wide novelty claim is made.

## 6. Why the other standard arithmetic encodings do not close the gap

Thue–Mahler/S-unit methods need a fixed form, a fixed finite prime set, or a stated moving-coefficient theorem with its height and exceptional-set conditions. In the direct encoding here the ordinary-prime set is variable. If all genuine source factors were known to lie in a fixed finite S, the primitive-divisor argument would already bound a: for a>=4 a primitive q in S must satisfy a=ord_q(2)/2. Thus proving that finite S exists is already a substantive uniform bound.

Eliminating ordinary factors instead returns to polynomials in the rank-two scalar group <2,5>, but the number of monomials and minimal blocks is not controlled by rank and signs alone, as Section4 proves. The existing bounded-syntax grammar theorem handles bounded syntax and therefore bounded expanded arity; neither (E) nor the bound on W has supplied that syntax bound.

The new coefficient criterion identifies additional information genuinely implied by a forest factorization and deliberately absent from the free countermodel. It is not legitimate to assert its useful hypothesis merely because the source value is 2^a+1. An equality at the single evaluation (Z,U)=(2,5) is not a polynomial identity.

## 7. Exact outcome

- Proven here as elementary consequences of unique factorization and the cited primitive-divisor theorem: row-group identity (R1); source independence (R2); the common-finite-rank equivalence; and the source-pair graph rank formula.
- Proven for a weaker polynomial class: a fully explicit family of distinct-term minimal unit relations of unbounded arity, together with its precise non-forest obstruction for even H.
- Proven for genuine forest polynomials: (L), (L1), and (L2), using the inherited positive-root propagation observation.
- Not proved: a common finite-rank description from H2, a uniform arity/signature bound from genuine source completion, a bound on the charged ancestor set, the useful real-root hypothesis in (L1), or the original a bound.

No new Lean execution, formal acceptance, official submission, or GitHub mutation was performed by this investigator. The symbolic proofs carry the arbitrary-size quantifiers; numerical examples are not a proof of H2. The parent may independently review and select these results for the shared report.
