# G59 extension: strict short third axis, first dimensions 11 and 12

This extends the finite seed atlas of G59, source commit 7b3cb38 (head cross-checked at 3f1cefd). It uses the actual two-width lift but no new global noncontained Gale elimination. C and M are distinguished below.

## M: exact arithmetic classification of all seeds

Set \(4\le a\le b<c<a+b-2\), \(c<(a-1)(b-1)\), \(\kappa=c-b\), \(d=a-2-\kappa\), \(s=a+\kappa-2\). The critical rank identity is
\[
 r(b)=\left\lceil ab/2-ad/4+ads/[4(2b+s)]\right\rceil .
\]
For each width parity and \(\kappa\), the correction term is positive and decreasing. At \(2b+s\ge ads\), it is at most \(1/4\), and the adjusted ceiling is thereafter constant in the parity, as all base fractional parts lie in the quarter lattice. Thus differences \(r(b)-r(b-2)\) can only change the expected \(+a\) finitely; to include both parities' first stationary step it is sufficient to enumerate \(3a+1\le b\le(ads-s+1)//2+3\). In strict short axis with \(a=11,12\) these ranges are admissible throughout. At \(b=3a-1,3a\) the known short-third small-aspect theorem gives both parity seeds. The genuine G59 lift propagates whenever the critical rank increment is \(a\). Every other increment before the stable threshold is directly filtered as a checkpoint, and all are either canonical nonnegative-budget or exact-checked.

The complete checkpoint counts are 29 and 34 for \(a=11,12\), respectively. Let \(E=ab-r\), \(L=a+b-2\), \(t=\max\{1\le t\le a:t(L-t+1)\le E\}\). Precisely 16 and 2 checkpoints, respectively, satisfy \(E\le tL\); those are applications of the previous complete canonical positive/equality results. The remaining 13 and 32 checkpoints all have successful exact certificates, including the last actual format (12,139,141,r811), checked with B and C swapped: profile [116,23], 3940 by 3938 compressed matrix, rank 3938, full rank 235188. The hardest a11 format (11,137,139,r735) has a 6140 by 6138 compressed matrix, rank 6138, full rank 209473. This proves every strict short-third-axis case for a=11,12.

## M: why each local exact certificate is sufficient

In a fixed candidate format let \(n=\lfloor r/c\rfloor\), and distribute \(hi=r\bmod c\) third-axis slots with \(n+1\) owners, and \(lo=c-hi\) slots with \(n\) owners. A profile \((h,l)\) records \(h\) of the former and \(l\) of the latter, forming one third-axis direct summand. Every owner belongs to one profile occurrence. In each summand the literal first/second derivative rows arise precisely from owners in it; the radial directions \(\langle x_i\otimes y_i\rangle\otimes C\) from all \(r\) points are present in every summand independently. One may therefore select a witness for a fixed profile while choosing external pairs either generic pseudorandom arrays or distinct coordinate cells. A sparse test replaces exactly the nonowner radials with coordinate tensors at complement cells of its chosen free set; this follows literally from the explicit nullspace injection. Reduction checks that the total pair radical span has rank \(r\).

After clearing all radials, use \(E\)-column projected pair matrices. For a slot with \(q\) owners, the checker row-reduces the stacked \(qL\) pair rows; it finds their exact left kernel and right cokernel. With all \(z_i\) equal to the designated basis slot initially, the projected map is block diagonal. Tilt \(z_i\) independently inside its profile, using the recorded seed. The left-kernel/right-cokernel contraction of the genuine derivative has blocks
\[
 H_{uv}=\left(\sum_{i\in u} z'_{i,v}K_{u,i} M_i\right)B_v \quad(u\ne v),
 \qquad H_{uu}=0,
\]
where \(M_i\) consists of the actual projected two-axis derivatives, \(K_{u,i}\) is the corresponding column range of the source left kernel, and \(B_v\) is the target right kernel matrix. A full-column rank derivative over GF(1009) gives full rank of the actual polynomial projected tangent over the rational-function field by eliminating a nonzero constant maximal minor and taking the first Schur term.

Even though the different profile witnesses may choose different pseudorandom/sparse external pairs, the full-rank tests define nonempty opens on the same irreducible affine chart of the actual first/second factor vectors and third marks supported only on their typed summand. For profiles of equal type, the witness transfers by label permutation. All opens thus intersect over an infinite extension, and in characteristic zero since each checked minor was already nonzero as a polynomial modulo 1009. Then for each profile the global literal tangent matrix spans its entire block, and their direct sum spans \(abc\). Finally a nonzero actual full-size tangent determinant has degree at most \(2abc\) in each factor entry and therefore is nonzero at some point of the integer grid \(\{0,\ldots,2abc\}\). This proves the required official witness for each format in the stated scope. It does not identify the field-1009 sparse external samples across different profile tests.

## C: replay

Exact modular Gaussian elimination uses integer-valued IEEE float64 temporaries passed to BLAS. All matrix widths are checked bounded below 20,000; each product of reduced representatives is at most \(1008^2\), and relevant raw accumulations are of size \(\ll 2^{53}\), so no floating approximation affects residues. The checker explicitly verifies every computed input kernel identity modulo 1009. Profiles are partitioned by capacities and replayed with recorded seeds, not random acceptance. Sparsity is a witnessed specialization, not an approximation or general-position substitution.

The durable adaptive search file is ATLAS_11_12.py. Locked certificate records specify format, critical rank, each block \([h,l]\), multiplicity, exact source and target nullities and derivative rank, seed, sparse flag, and full literal tangent rank. The arithmetic replay checks checkpoint counts, existing positive classifications, strictness, owner/slot totals, and every formula. A finite list of such GF tests plus the genuine width lift is the mathematical all-width result for only the stated first dimensions.

## O

Unbounded first dimension and general \(+a-1\) breakpoint lifts remain open, as do all-dimension noncontained Gale and official Lean acceptance.
