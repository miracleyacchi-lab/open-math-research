# Independent review of the polynomial-signature manuscript

2026-12-07 JST. Reviewer: `/root/global_arithmetic`.

Reviewed file: `/workspace/scratch/82fca10a0566/next_polynomial_signature.md`.

Reviewed SHA256:

```text
7e4a4e5498e443e46bc528a23977dc4b7c937391eee294a506012198782f159f
```

**Disposition: PASS.** The final manuscript's universal statements, fixed genuine controls, and stated limitations are mathematically consistent. No further mathematical correction is requested. The manuscript does not prove an upper bound on the degree, on the multiplicity at 1, or on either source exponent.

## 1. Exact jets and the count of zero-valued vertices

I independently differentiated the actual recursion. The conditions for F_p(1)=0 require w_p=0 and integer unit values at every child, with product one. The displayed first derivative follows without an illegal division by a zero child value. When that derivative also vanishes, the displayed second derivative is the second logarithmic derivative of the multiplicative part of the row at a point where that part equals one. Its term -h_p has the correct sign.

The induction for Z(T)<=2L(T)-1 and its strengthened positive-root-value variant is valid. For branching degree d>=2, summing the child bounds and accounting for at most one new zero gives the stated inequality. At a unary positive vertex the child value is positive; at a unary zero vertex its child value is exactly one. These are precisely the two places where the stronger inductive hypothesis is needed. A unary negative vertex introduces no zero. The empty-child case is handled at the leaves. Summing over r nonempty tree components gives Z(F)<=2L(F)-r.

This counts vertices with a zero, rather than summing their multiplicities. The manuscript correctly makes no conversion of this leaf-dependent count into an absolute size or multiplicity bound.

During review I requested support for the claim that the second logarithmic derivative at 1 can have both signs. The author added the genuine 1231 control and replaced the more restrictive wording about child polynomials by the accurate statement about genuine tree polynomials with unit value. I checked its complete rows, the jets (-1,-3,-18), and the value 9. The same tree supplies F_11 with second logarithmic derivative -14. The final wording and controls justify the claim without assuming that every displayed local tree completes a source.

## 2. Double-zero construction and exact fixed controls

I independently expanded the first two jets of

\[
A=5^w Z^t(Z^r-1)(Z^s-1)-1,
\quad B=Z^u(Z^m-1)-1,
\quad F=Z^mAB-1.
\]

They give F(1)=F'(1)=0 and

\[
F''(1)=-2\{5^wrs+m(m+u)\}<0.
\]

Thus the multiplicity is exactly two throughout the stated formal parameter family. Primality and unique supply are not automatic in that family; the manuscript imposes them separately on its fixed examples.

For the pure root 19051, the charged root 4089307, and the 3-free root 14045431, I checked the parameter substitutions, all complete integer rows, degree and total charge, and the second derivatives -46, -1070, and -118. The stated values F(-1)=4 and 100 for the first two examples also agree with direct substitution.

Independently of the author's checker, I used integer trial division through the square root to verify all 19 distinct prime labels appearing in the five fixed controls. This was a check of the concrete examples, not a search for additional trees. I also evaluated and differentiated the factored expression for the 3-free witness directly, obtaining

\[
A(2)=7873,\quad B(2)=223,\quad F(2)=14045431,
\quad F'(2)=173351916.
\]

Consequently

\[
\epsilon_F(2)=\frac{9613488}{14045431},
\qquad
\epsilon_G(2)=\frac{-18477374}{14045431}<-1.
\]

The witness is pure, contains no 3, and has k=kappa=2. It disproves the proposed lower bound epsilon_G>=-1 even under those additional local restrictions. It does not disprove the existence of some other uniform constant, and the manuscript correctly does not claim that it does.

## 3. Bivariate versus specialized multiplicity

The complete 79,157,313,2503,20023 chain gives

\[
P(Z,U)=UZ^{12}-Z^8-Z^7-Z^6-Z^3-1.
\]

I checked P(1,U)=U-5, P(1,5)=0, and P_Z(1,5)=36. Hence kappa=0 and k=1 exactly. Its other specialization is 4096U-457 and evaluates to 20023 at 5.

The description by the shifted coefficients J_(p,j)(U) is correct: polynomial multiplicity is determined by the first coefficient that is not identically zero, whereas specialized multiplicity is determined by the first coefficient not vanishing at 5. An increase in multiplicity forces U-5 to divide the first nonzero polynomial coefficient. The manuscript does not remove a specialized (Z-1)^k from a bivariate polynomial when only kappa is available.

## 4. Cyclotomic classification and the actual sources

The classification of Phi_n factors for n>1 follows from the inherited primitive irreducible core theorem. A cyclotomic divisor must equal that core under primitive positive-leading normalization. Its leading coefficient forces total W=0. A pure internal tree has a positive real root greater than one, which remains after removing Z-1 and contradicts cyclotomicity. A pure leaf has polynomial Z^h-1 and prime label 2^h-1, forcing h prime and leaving exactly Phi_h.

This proves the statement at -1 and the complete gcd with Z^N+1. The only possible common factor is the simple Z+1 from the vertex 3, and it occurs precisely when N is odd. There is no omitted higher cyclotomic factor and no missed repeated factor.

For a genuine completed binary source, unique supply places the vertex 3 at a source root exactly when a is odd. Thus the source-product gcd is exactly the one stated. The analogous five-source statement follows from odd e. Exact E forbids simultaneous supply from two sources, so these conditional signatures do not authorize placing the prime 3 in both forests.

The resulting source resultant for p!=3 is a nonzero integer, and reduction at the common residue 2 proves its divisibility by p. The size estimate retains the leading five-charge and the degree. Neither a polynomial source identity nor an upper bound for a follows from this divisibility and size estimate.

## 5. Degree-dependent multiplicity bound

I read the companion `/workspace/scratch/82fca10a0566/next_source_lift.md`, including its exact ancestor-path derivative identity and the complete leaf-grid proof of epsilon_F(2)<197/24. In particular, the bound is for the genuine full tree polynomial, not for its irreducible quotient after removing Z-1.

The identity epsilon_F(2)=k+epsilon_G(2) is correct. For every root alpha in the strict rho disk,

\[
\operatorname{Re}\frac{\alpha}{2-\alpha}
> -\frac{\rho}{2+\rho}.
\]

This is the leftmost real part of the image of the disk under that fractional linear map; equivalently it follows by direct minimization on its boundary, with the minimum at -rho. Summing gives k<197/24+[rho/(2+rho)]d. Substituting d=H-k gives precisely the manuscript's constant and coefficient

\[
\frac{197(2+\rho)}{48(1+\rho)},\qquad
\frac{\rho}{2(1+\rho)}.
\]

The coefficient is approximately 0.297. This is a restriction proportional to the uncontrolled degree, not an absolute multiplicity bound. The formula for the Mersenne-leaf core approaches -1 as an expression in h; it is not a claim that infinitely many Mersenne primes have been proved to exist. The fixed 3-free counterexample independently rules out extrapolating that expression into a universal lower bound -1.

## 6. Final scope

The final manuscript clearly distinguishes universal identities, finite exact controls, and the unresolved source-completion question. The fixed controls are complete genuine local trees, not complete H2 witnesses. There is no extrapolation from their multiplicities to k<=2, no proof of a degree-independent lower bound for epsilon_G, and no assumed bound on leaf count, charge, or polynomial degree.

The independent checks above support the stated conclusions only. They are not a new Lean proof, a formal acceptance, or a solution of H2.
