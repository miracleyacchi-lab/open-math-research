# Exact support-union injection for the actual normalized product-Cauchy compatibility

This is an exact useful generic matrix fact for the bounded residual after the shared nodal curve-only compatibility and physical transverse detector repairs. It supplies independent coordinate matching slots in any remaining nonzero finite-dimensional conormal subspace. It does NOT say the actual full owner detector rows can realize those arbitrary coordinate selectors.

Use the generic virtual compatibility matrix T0 from the accepted rectangular product-Cauchy Fourier theorem and its actual shared nodal vertex-product specialization. Its transpose acts on the l×m LL coefficient matrix c, with hk output constraints. In the main orientation h≤l, m≤k. Other physical orientations may first exchange A/B as in the previous source. Assume the actual graph connected so vertex-product image has only total product constraint, and use its common rank-open pullback to the actual edge parameter torus.

Fix any sets I of s low rows and J of t low cols. Let U⊂C^(l×m) be the coordinate subspace supported on the union of those rows and columns:

    U = (I×all low cols) ∪ ((low rows outside I)×J).

This is the direct sum of the two disjoint rectangular coordinate sets in parentheses. Suppose there is h1∈[0,h] such that

    s≤h1,   h2=h−h1>0,
    h2≤l−s,
    h2 k ≥ (l−s)t.

For s=0 use h1=0; trivial empty pieces can be ignored. In particular when h,l,k,m→∞ with fixed positive aspect and s,t bounded, these gates hold for h1=s once widths sufficiently large (h≤l; h2 k grows quadratically while (l−s)t linearly). The first rectangular piece has dimensions s×m with h1≥s and k≥m; hence the simple both-wide product-matrix rank gives injection of the TRANSPOSED compatibility on that coordinate piece.

For a witness choose the effective X row matrix block supported: rows in I have nonzero entries only among h1 selected high-row source coordinates, rows outside I only among the other h2 source coordinates. This separates the two parts of U into disjoint target HH output bands of the dual compatibility. On the second piece, the product-Cauchy all-rectangle theorem (or simple both-wide variant) gives transpose rank (l−s)t, because h2 k≥(l−s)t, h2≤l−s and t≤k. The two nonempty rank-open specializations may be intersected on the common parameter space of the block-supported X, unrestricted shared Y, and shared vertex products. For a prescribed piece its needed motion variables are free, and products can be specialized by the connected graph map; unused products absorb any total equality, or solve the usual one common power equation. Each piece's attained nonzero minor is an open condition. Thus there is one common actual virtual specialization with each piece injective and hence injection on all of U.

This yields a nonempty rank-open of T0 restriction to the literal union U in the FULL unrestricted effective motion family: we only used the block-supported choices to witness it. Pull back through the actual connected graph vertex-product map and intersect the nonempty generic physical edge-label and denominator opens as before. For any fixed bound L on s,t, all the corresponding finitely many support-union injection opens can be intersected. With literal large enough widths, a common actual generic effective T0 therefore has

    ker T0 ∩ U = {0}

for EVERY union of at most L selected rows and L selected cols. Note that every further actual residual conormal subspace after imposing any already-proved detector rows is a subspace of ker T0, so inherits this property. No independence from those additional constraints is assumed.

## Consequence: adaptive independent coordinate matching

Let V⊂ker T0 be any remaining nonzero finite-dimensional linear subspace. Let I,J be previously used or forbidden row/col index sets within the above size bound. Since V has no nonzero vector supported in their union, some coordinate c_uv with u outside I and v outside J is nonzero on V. Choose that coordinate linear functional. Its restriction to V has rank one, so the new kernel in V loses exactly one dimension. Repeat, adding the chosen u,v to the forbidden sets each time. If dim V is bounded and the incidence gates hold for those bounds plus the initial forbidden indices, this gives a complete independent coordinate measurement set with all chosen row indices distinct and all chosen column indices distinct, avoiding any prescribed bounded forbidden row/col sets.

This is stronger than knowing each individual generic LL variable can be nonzero; it gives an actual coordinate-pivot matching for the exact residual conormal after prior genuine detectors. It may help allocate constant many exceptional owner detector directions using the effective X,Y kernel motion polynomials. But those directions still have shared physical mark supports and their Schur corrections must be proved to realize the coordinate measurements or independent equivalents. This support lemma does not solve that remaining physical step.