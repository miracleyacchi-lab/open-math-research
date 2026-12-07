# Final independent review: arbitrary surplus and the quadratic parity tail

2026-12-07 JST. Reviewed by the arithmetic/proof-inventory agent. I found no gap in the new arbitrary-surplus construction or its use in the quadratic tail. This is a mathematical and exact-arithmetic review, not Lean verification or a proof of the still-unbounded remainder.

## Reviewed mathematical dependencies

I read the complete files `geometry/ARBITRARY_SURPLUS_SCALED_COPY_PROOF.md` and `literature/ADAPTIVE_IDEAL_BOREL_AUDIT.md`, and the complete main `PROOF.md`, with particular attention to its Sections1,6,8. I also read the full predecessor width-one transfer note and exact parity-anchor proof, rather than just their headline results.

The new scalar nu1 gadget is directly checkable: its first three homogeneous rows have determinant170, and the left kernel (-60,11,-36,85) annihilates all three columns. For alpha=(1,-1,0), its inhomogeneous residual is

\[
-36(1-2^n)+85(1-2^{n+2})=49-304\,2^n\ne0.
\]

The nu3 five-slice scalar gadget is exactly the small integer gadget independently reconstructed in the previous audit; its positive leading term dominates from exponent4 onward. No new larger-exponent scan is needed.

Scaling the nodes of one gadget by rho and making the stated invertible variable substitution scales its four row families by rho^3,rho^4,1,rho^2. Normalizing the left kernel by these inverse row factors leaves the inhomogeneous detector equal to rho^n times the original scalar value. The extra t^2 factor in the fourth row is canceled by its rho^-2 normalization. The square padding blocks have full homogeneous rank: the nu1 four-node matrix uses powers0,2,3,4, whose missing linear coefficient prevents four positive roots; the nu3 E-pair blocks use distinct t and distinct t^2.

I independently rederived the scalar monomial coefficient. The constant and linear terms contribute -1. Above degree s, the convolution has b copies of l followed by l-1,...,1. The alternating sum is floor(l/2) for even b and ceil(l/2) for odd b. Thus the coefficient is exactly

\[
\left\lfloor\frac{l+(b\bmod2)}2\right\rfloor-1,
\]

which is positive for l>=4. The degree constraint is b+l<=s.

## The adaptive ideal argument is valid

For a lower ideal I of size d, its beta/chi projection is a Ferrers diagram J. If e_j is the prefix sum of row lengths, e_j+l runs bijectively through0,...,|J|-1 on J. Therefore the weights d*i+e_j+l are distinct on I. Scaling the d gadgets by6^g produces an ordinary Vandermonde matrix after removing the nonzero row and column factors. This proves every ideal detector symbolically.

The ideal-dependent assignments change only the coordinate values of the pure tails. They do not change the mixed marks, the named unused covectors, their common kernels, or the Borel group. Each assignment extends to a permutation of the complete reserved monomial lists, so the radial interpolation span and homogeneous free modes remain unchanged. The largest required degree is controlled by e_j+l+4<=d+3; hence s>=d+3 suffices.

This distinction is essential. A single fixed assignment for every ideal would incur a divisor-sum degree obstruction, which I independently checked earlier. That obstruction does not apply when the pure block may depend on the ideal. The fixed-point criterion requires one actual detector per ideal.

For each ideal, the resulting nonzero augmented minor is a polynomial, after clearing fixed nonzero denominators, on the same restricted mark space. Freeze the constructed pure block for that ideal. The finitely many detector opens, homogeneous-injectivity opens, and generic-core open then intersect. Thus one common mark tuple has every necessary detector. The star/E tuple used to exhibit nonzero minors need not itself have generic core dimension.

The general Borel reduction also passes review. The universally bad d-plane locus is closed and projective. The connected solvable pointwise-support stabilizer preserves the full intrinsic block family. Its shears force an invariant bad plane into the unused d-by-d-by-d tensor sector; otherwise d independent shear differences and the original vector contradict dimension d. Torus invariance makes the plane coordinate, and triangular invariance makes its coordinates a lower ideal. The explicit determinants exclude all such ideals. Since the unused sector is contained in K, dim K>=d and the extension argument for residual spaces smaller than d is valid. Successive actual blocks therefore remove min(d,remaining dimension).

The restricted-core hypotheses and first-vector capacities are explicitly retained. The pure-block family used after specialization is unrestricted, so the cross-head commutator opens can intersect the stack minor. Restricting the final family to the displayed t,t^2 monomial chart would require a separate argument; the main proof correctly avoids that restriction.

## Arithmetic, small cases, and bounded factors

`QUADRATIC_BOTH_PARITY_TAIL.md` proves all exact surplus intervals and the strict width-one switch. For G=a-4 ceil(a/5), the companion nu1 surplus G+2 is available at a13, a17, and every odd a>=19. At a15 the missing nu1 surplus-five hypothesis is not used: the separate nu3 surplus-three to nu1 surplus-one bridge starts416 and reaches the direct odd tail at1261.

The manuscript's formula L is exactly the first width of parity (a-1)/2 satisfying (G+2)(2L+a-2)>=a(a-2)^2. At the bridge switch, the old candidate is one point too large, and the direct lower-surplus count takes over at the next required width. No equality of rational thresholds with an integer width is assumed.

The proof L<3a^2 is uniform: for a>=17 its sufficient numerator is

\[
a^3-15a^2-32a+36=(a-17)(a^2+2a+2)+70>0.
\]

The values a13 and a15 are handled explicitly. The main proof's bounded-factor argument also passes: a nonzero maximal minor of the original tangent Jacobian has degree at most2am^2 in each variable, so the full integer product grid supplies fixed factors in the exact stated Fin domain. Surjectivity then holds for every target tensor with those factors fixed. The separate dominance and dimension argument correctly concludes generic rank, not a uniform upper rank bound for every tensor.

## Executed verification and final scope

The standard-library checker `check_quadratic_arithmetic.py` passed targeted gate and ceiling tests at23 selected first dimensions, including the small exception, all displayed table entries, congruence transitions, and large arithmetic controls. It checks the last valid bridge and first invalid candidate, direct critical-interval endpoints, source capacities, the boundary obstruction and quadratic bound. It performs no tensor-rank computation and no full-width scan.

The root's18 literal rank controls are separate evidence and are not counted as independent runs by this agent. The infinite conclusions here rest on the symbolic determinant and arithmetic proofs.

The prior nu1 multi-triple theorem still supplies the bridge companion when a is1 or7 modulo10; the new nu1 theorem handles the other needed cases. Earlier complete small-axis results remain stronger than some displayed sufficient starts. The new conclusion is a uniform quadratic tail for both width parities. Earlier anchors below that tail remain an unbounded family as a varies.
