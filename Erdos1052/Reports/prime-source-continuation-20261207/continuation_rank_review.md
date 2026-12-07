# Independent review: source rank and leading forest coefficient

2026-12-07 JST. Reviewer: `/root/prime_rigidity`.

Reviewed manuscript: `/workspace/scratch/82fca10a0566/continuation_global_arithmetic.md`, by `/root/global_arithmetic`.

Reviewed SHA-256: `050da01b3709a22e0adcf45091a0848780891305815c46565731d96cf64b3448`.

The manuscript was read in full, and the subsequently added Section 5.1 was checked separately. The review covers the mathematical statements and their stated scope, including the distinction between actual exact-balance forests and the free polynomial class. It does not certify a literature-wide novelty search or a formal Lean verification.

## Verdict

**Pass for the results actually stated. No proof of H2 or new universal finiteness bound follows.**

I found no mathematical error in the row lattice identity, primitive-source independence, source-pair graph rank, polynomial countermodel, irreducibility argument, highest-five-variable coefficient identity, or the actual exact-balance control in Section 5.1. Two wording corrections were requested and applied before the hash above was recorded:

- The coefficient magnitude one assertion now explicitly concerns the bivariate polynomial. After specializing U=5, the Z coefficient is -6.
- The R_a are now called ordinary source parts for arbitrary exponent candidates; identification with a product of distinct roots is restricted to actual H2 solutions.

These changes matter because neither specialization nor squarefree ordinary supply is automatic in a free candidate model. The final draft preserves both distinctions.

## 1. External arithmetic inputs

### Evertse–Schlickewei–Schmidt

I independently opened the [author PDF](https://arxiv.org/pdf/math/0409604) of J.-H. Evertse, H. P. Schlickewei, and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807–836. I checked the introduction, Theorem 1.1 on printed page 808, and the scalar-versus-tuple rank discussion on printed page 810.

The theorem bounds nondegenerate solutions of a fixed n-term equation in a subgroup of (K*)^n of rank r by exp((6n)^(3n)(r+1)). A scalar group of rank r' gives a full n-fold product of rank nr'. The manuscript correctly retains n and r and does not turn a bound in each moving group into a bound on their union. No conclusion about all possible alternative encodings is warranted by this observation; the manuscript does not claim one.

### Primitive divisors

I independently opened the [original Birkhoff–Vandiver scan](https://nonagon.org/ExLibris/sites/default/files/pdf/Integral-Divisors-Birkhoff-Vandiver-1904.pdf), *On the Integral Divisors of a^n-b^n*, Annals of Mathematics 5 (1904), 173–180. The definition on printed page 173 and Theorem V on printed page 177 were checked; the theorem statement was also inspected in the page image because the OCR renders the inequality poorly.

For coprime positive a>b and n>2, the theorem supplies a nontrivial primitive divisor except at (a,b,n)=(2,1,6). Its definition implies that any prime factor of such a divisor is primitive. For bases 2 and 5 with b=1, the relevant prime therefore has the stated exact multiplicative order. This suffices for the manuscript's applications at n=2a with a>=4 and n=2e with e>=2. The Zsigmondy bibliographic record was not treated as a full reading of the German original.

## 2. Exact row lattice

For distinct odd ordinary primes p outside {2,5}, the independence of 2, 5, and f_p=(p+1)/p is valid without any closure hypothesis. In a nontrivial integral relation, choose the largest p with nonzero exponent. If q<p is another ordinary prime, then q+1<p, so neither the numerator nor denominator of f_q is divisible by p. The p-adic valuation of f_p is -1. This removes the chosen exponent and then all the others.

For a set closed under ordinary factors of p+1, all those factors are smaller than p. Ascending induction expresses p=(p+1)/f_p using 2, 5, and preceding ordinary primes. Thus both inclusions in

    <2,5,f_p:p in P> = <2,5,p:p in P>

hold. The integral triangular matrix has diagonal entries -1 in the ordinary-prime block, so it gives equality of lattices, not merely equality after tensoring with the rationals. Repeated ordinary factors and collisions do not invalidate this identity. Their inadmissibility for actual E is a separate issue.

**Scope:** this rules out rank compression by retaining every individual row factor. It does not rule out all possible aggregated encodings.

## 3. Source independence and graph rank

For a>=4, a primitive prime divisor q of 2^(2a)-1 has ord_q(2)=2a. It divides 2^a+1, cannot equal 2 or 5, and cannot divide 2^b+1 for 0<b<a. The last assertion follows because such divisibility would force 2a to divide 2b. Choosing the largest index in a finite relation therefore proves independence of R_a modulo <2,5>. The base-5 argument is identical for e>=2; there is no exceptional exponent in that range.

The small-index exclusions are indispensable and are stated: R_2=1, while R_1=3 and R_3=9 are dependent. They do not affect the finiteness equivalence, since an infinite exponent set still has arbitrarily large finite subsets with indices at least four.

The claimed equivalence is exact: a single common finite-rank scalar group contains all these R_a if and only if the exponent set is finite. Thus a proposed proof of the former would already establish a-finiteness. This equivalence is not new evidence that such a common group exists for all H2 solutions.

For the two-coordinate pair formula, the left R_a classes and the right S_e classes are independent in separate coordinates. An edge gives the integer vector E_a+F_e. On the rational vector space spanned by the vertices, the transpose-incidence kernel consists of assignments with alpha_a+beta_e=0 on every edge. Each connected component contributes exactly one free parameter. Therefore the edge-generated subgroup has rank V-c. Since every vertex is incident to an edge, c is at most either side's vertex count, yielding the claimed lower bound by the larger side count.

No scalar independence between the base-2 and base-5 families is assumed or proved. The manuscript correctly makes this distinction explicit.

## 4. Free polynomial control and irreducibility

For H>=4, the geometric sum in

    P_H(Z,U)=UZ^H-UZ-Z-Z^2-sum_(k=4)^(H-1) Z^k+1

gives 10+2+4+sum_(k=4)^(H-1)2^k=2^H, including H=4 when the sum is empty. Hence P_H(2,5)=2^(H+2)+1.

The associated signed relation has H+1 numerically distinct terms. All terms on one side are positive, and there is only one term on the other side. Every zero subsum must contain the latter term and then all terms on the former side. This proves minimality without a degeneracy or repeated-term loophole. It still does not impose recursive forest realizability.

The carry list is correct, with the convention t_j=(t_(j-1)+r_j)/2 for the coefficient sequence r_j of P_H(Z,5)-Z^(H+2)-1. The specialized coefficients are 0,-6,-1,0, then -1 through H-1, followed by 5,0,-1. They give 0,-3,-2,-1, repeated -1, then 2,1,0. A bounded carry alphabet therefore does not bound the length of this weaker polynomial class.

For even H, write P_H=A_H U+B_H with A_H=Z(Z^(H-1)-1). The possible common zeros are Z=0 and the (H-1)-st roots of unity. They are excluded by B_H(0)=1, B_H(1)=3-H, and B_H(zeta)=1+zeta^3 at the other roots. Since H-1 is odd, such zeta has odd order and cannot satisfy zeta^3=-1. Thus gcd(A_H,B_H)=1. The polynomial is primitive over Q[Z] and linear over Q(Z), proving irreducibility in Q[Z,U].

A genuine rooted-tree polynomial has constant coefficient -1 because every h_v>=1. A nonconstant forest polynomial with constant +1 would have a positive even number of roots and would factor into at least two nonconstant rooted-tree polynomials. Irreducibility therefore excludes every even-H member of this family from the recursive forest class itself. This is stronger than merely observing a composite label, but it also limits what the example proves: it is not a genuine prime forest and cannot be used as an H2 counterexample.

The phase observation H=2 mod4 is arithmetically correct; it does not certify the remaining H2 filters or the second source.

## 5. Leading five-variable coefficient

The identity

    [U^W]P_F = Z^(H(A)) product_(T component of F minus A) P_T(Z)

is valid for every finite recursive forest with h_v>=1, w_v>=0, W>0, where A includes all charged vertices and their ancestors. At each charged-ancestor vertex the subtree has positive U-degree, so subtracting one cannot affect its leading coefficient. Every wholly pure child subtree contributes its entire polynomial. Iteration retains all such factors, including whole pure roots outside A.

Every pure tree polynomial has constant -1 and positive leading coefficient. Leaves have polynomial Z^h-1. At an internal pure vertex, choose the largest positive real root among its child polynomials, which exists by induction. The parent equals -1 there and tends to positive infinity. It therefore has a positive root greater than that value, hence greater than one. This proves the stated equivalence between the absence of positive roots above one in the leading coefficient and every outside component being a leaf.

Under that equivalence, the order of vanishing at zero is H(A), while the order at one equals the number of outside leaves, since each Z^h-1 has a simple root at one. Therefore

    |F| <= ord_0([U^W]P_F) + ord_1([U^W]P_F).

No cancellation can remove these roots in a product. The inequality needs h_v>=1 and the real-root hypothesis. Neither hypothesis concerning the leading coefficient is inferred from its value at (2,5), and the manuscript does not silently make such an inference.

### Actual exact-E control

The newly added (a,e)=(18,4) example was checked directly. The displayed D_2 and D_5 contain distinct primes, all source and row factorizations are correct, and each ordinary prime has one supplier. The resulting integer is

    n = 146361946186458562560000,

and exact integer multiplication gives the source-row product 292723892372917125120000=2n.

The binary charged ancestor set is {19,37,109}, with h-sum 2+1+1=4 and total five charge two. The pure components 13->7 and 11->3 have polynomials Z(Z^3-1)-1 and Z^2(Z^2-1)-1. Their product with Z^4 is exactly the claimed leading coefficient. Both pure factors equal -1 at one and have positive roots greater than one.

This example rigorously prevents treating the useful real-root exclusion as a consequence of general exact balance, primality, or unique supply alone. Since e=4<41, it says nothing against an additional argument using the literal H2 restrictions. The final draft states this limitation.

## 6. Publication boundary

The elementary universal formulas and the two explicitly cited external inputs support the manuscript's exact conclusions. The local arithmetic control is a check of a known actual balance, not an exhaustive search or an H2 witness. No new Lean run or kernel acceptance was performed in this review.

These results may be published as a rigorously scoped continuation: they identify why several direct finite-rank or bounded-carry routes cannot supply the missing quantifier, and they extract a real structural property of genuine recursive forests. They must not be described as a solution of Erdős 1052, as an unconditional uniform bound, as a counterexample to H2, or as a proof that every possible S-unit or Subspace-Theorem approach fails.

The distinct missing claims remain a common source-group bound, a genuine-forest arity or complexity bound, or another arithmetic obstruction valid over all admissible sources. The manuscript leaves them open rather than assuming them.
