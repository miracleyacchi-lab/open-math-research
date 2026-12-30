# H=C+1 actual owner graph: all signs and removal of the shared-fiber count gate

This consumes the independently accepted physical owner graph of AOP-Certificate-Perfect-OneOwner-HCPlusOne-Physical-Graph-Direct-Repair.md. Keep all its actual core and graph hypotheses: full even physical paired subproduct with half capacity M/2≥w+1, one owner, H=C+1, n≥1, m≥2, old P=(M−1)n−H>0. Let the expected mixed excess be an arbitrary integer e:
    P m+Q n+C=M n m+e,
with positive inclusive Q and α=Q−1 external A-fibers. The actual mixed rank attains min(expected,ambient) for every such count. In particular no s≥2 restriction remains in the perfect case.

For e≤−1 (lower slack k=−e≥1), the direct near-boundary owner-slot theorem applies: H≥C and k≥H−C=1, and old projected packet availability follows from the actual retained graph capacity H≤q0−1≤(q0−1)n (use g=1). This gives expected independence. It also includes nonpositive α=0 when feasible. We focus e≥0.

The earlier owner graph gives Q_poly=C[x]_{<n+H}, true projected owner tangent T0 of codimension1, and cokernel functional ℓ annihilating P_τ A with P_τ degree H. Since P_τ has H simple nonzero roots, ℓ is nonzero on at least one monomial x^c, 0≤c<H. Keep the same old radial witness and genuine owner at B slot b0. With B'=complement dimension m'=m−1, the external count now satisfies
    α n=(n+H)m'+1+e.
In particular α>m'; put s=α−m'≥1, L=m'H, so s n=L+1+e.

## A. At least two shared labels

Take the m' private true binomial labels E_H−z_i E0 on the B' basis, with z_i all m'-th roots, as in the original packet. Use the exact Fourier row cycle of length L. Choose c0 in [0,H−1] with ℓ(x^c0)≠0.

If n≤L, choose s shared true monomial labels with starts p_j=c0+j n mod L and corresponding genuine B' Fourier vectors. The circular sequence of s n consecutive A-column row positions spans every row since s n≥L+1. The first position p0 repeats at global position L, which lies in a DIFFERENT shared fiber because n≤L and there are at least two. Select the relation between those two unit columns; undoing the private quotient adds unique compensation in the private columns, without altering the shared coefficients. It is a true packet kernel vector, whose coefficient in the first shared fiber is exactly a0 (its first A-column). Other kernel dimensions are allowed if e>0.

If n>L and s≥2, the first shared start p0=c0 alone already fills the entire circular row space. Choose the second shared label at exactly the same start p0 (same physical W monomial and B' label), and all other labels arbitrarily of this type. The first A-column in the first and second fibers are duplicate units, now necessarily in distinct shared physical labels. Their difference gives a kernel vector with coefficient a0 in the first one. Repetition is allowed at this rank specialization; the final nonzero rank minor is an open physical witness.

In either case the complete packet fills Q_poly⊗B'. Move the first shared actual B-label toward owner b0 by adding t b0. The selected packet kernel projects under this derivative to x^c0⊗b0, with nonzero owner coker evaluation. The rank-deficiency of the whole projected upper system is exactly one at t=0 (packet full, owner T0 codim1); the induced kernel→coker map is nonzero. Choose a full-size minor using a kernel basis vector and the invertible rank block, or equivalently the first-order Schur complement; its coefficient in t is nonzero. Thus full row rank holds for some actual t≠0 even when the matrix has additional upper-excess columns.

## B. Exactly one shared label

Here s=1 and n=L+1+e>L. We use a slightly different exact private quotient, with no DFT requirement. Choose m' distinct nonzero complex numbers z_i such that (x^H−z_i) has no common root with P_τ. This is possible by avoiding the finite set of H-th powers of the roots of P_τ; also makes the binomials pairwise coprime. The actual private W labels E_H−z_i E0 remain pure on independent B' basis b_i. Their quotients are exactly C[x]/(x^H−z_i).

Use the one shared true W monomial E_c (0≤c<H) with actual B' vector ∑ b_i. Its A-fiber projection to those quotients is f↦(x^c f mod (x^H−z_i))_i, deg f<n. It is surjective because the product
    F(x)=∏_i (x^H−z_i)
has degree L<n, the binomials are pairwise coprime, and multiplication by x^c is invertible in each factor quotient (z_i≠0). The ordinary Chinese remainder theorem gives surjectivity from deg<L polynomials. In particular f=F(x) (degree L<n) is in the shared projected kernel, and supplies an actual packet relation after compensation in the independent private columns.

We can choose c such that ℓ(x^c F)≠0: since gcd(F,P_τ)=1, multiplication by F is invertible in C[x]/(P_τ), and the residues of x^c F for c=0,...,H−1 form a basis there. The functional ℓ vanishes on P_τ times A, and all polynomials x^c F have degree≤L+H−1<n+H. Thus its quotient functional is nonzero on at least one such basis element.

Move this sole shared true B-label by adding t b0. The chosen kernel's derivative component in the owner slot is exactly x^c F, with nonzero ℓ. As above the upper matrix has exactly one remaining coker direction and nonzero induced repair; one actual t gives full rank. This covers s=1 including the original perfect corner.

All owner tangent and graph details, actual pure-factor realization, and independent old radial marks are identical to the earlier graph theorem. The C+1 one-owner mixed boundary thus has no shared-count restriction and all expected signs under the retained true core/H gates. No multikernel repair when H>C+1, arbitrary K, parent pure global rank, Lean or priority is asserted.
