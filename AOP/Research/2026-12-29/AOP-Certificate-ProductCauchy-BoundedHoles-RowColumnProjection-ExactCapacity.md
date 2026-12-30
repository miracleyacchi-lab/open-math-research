# Product-Cauchy normalized compatibility: projection capacities on rectangle+partial+bounded holes

This is the exact finite-forbidden grouped detector-slot lemma needed for constant residual repair. It strengthens mere support-union avoidance. It applies to the actual normalized compatibility family via the connected graph vertex-product pullback, but does not infer physical detector realizability.

## 1. Layout and notation

Use the accepted virtual product-Cauchy T0, viewed as a linear map on the l×m LL coefficient coordinates to hk HH constraints (the transpose of the previously displayed matrix). Main orientation h≤l,m≤k. Restrict variables to a set S with the following shape:
- a full rectangle R_full × J_full of sizes L and B;
- optionally one extra partial low row on a subset of J_full;
- at most R_bound further low rows with 'hole' positions only in a fixed bounded set J_hole⊂J_full.

All these rows are disjoint. Thus all allowed variables lie in at most L_all≤L+1+R_bound low rows, and all B columns. This is exactly the complement after ordinary transverse strip and HH whole-star packing pivots: unused slots in packed full reserved rows may be retained as holes if those holes are placed within the same final bounded col set; the last packing row may be partial. Take the literal T0 maximal rank hk on S (prove by the rectangle+partial-row subset, as previously), and put δ0=|S|−hk≥0. It need not be bounded when true lower slack Δ grows; the projection rank estimates below handle that too.

The full product-Cauchy theorem gives generic transpose injection on any rectangle whose coordinate count does not exceed the appropriate HH source rectangle; one added partial row or partial col also has expected rank. The latter follows by adding the whole extra row/col, choosing independent new vectors, and permutation symmetry of the other index that keeps the whole base rectangle intact. These are exact nonempty rank-opens in the virtual effective variables and vertex products. When splitting source high-col indices into groups we may witness rank with Y block supported on the corresponding low cols. The row X and shared products can remain common: each group's expected-rank open is separately nonempty with its free variables, hence intersect in the irreducible full common parameter space. If some products are unused they can absorb total graph product equality; otherwise solve the same one nonzero power condition of the earlier Fourier witness. Thus each block-supported witness gives a genuine generic rank-open on the FULL unrestricted actual effective-variable family. The connected graph pullback remains as before.

## 2. Fresh full low row, avoiding finitely many low cols

Fix any u∈R_full, and bounded set F⊂J_full containing J_hole and any forbidden low cols. Set f=|F|. We estimate the rank of projection of ker(T0|S) onto the coordinates of row u in J_full\F.

The kernel of that projection is exactly the kernel of T0 restricted to S' obtained by deleting these B−f complete row coordinates. Split S' into the F band and rest. Enlarge the F band if necessary to all L_all rows times F; its coordinate count ≤L_all f. The rest has NO hole rows, because F contains J_hole, and consists of the full rectangle with row u removed and cols F removed, plus the original single partial row restricted to those cols.

Choose k1=ceil(L_all f/h) when f>0, else 0. Require literal k1≤k, h≤L_all, f≤k1 (latter follows from h≤L_all), and in the nonempty rest use one of the all-rectangle theorem's applicable orientations (sufficient h≤L−1, B−f≤k−k1). Give Y block support sending low-col band F only into k1 high-col source indices and the remaining low cols only into the other k−k1. The F band has exact transpose injectivity because L_all f≤h k1. The remaining rectangle+partial row has exact rank min(h(k−k1),its coordinate count). They occupy disjoint HH constraint bands. Therefore, even for the original S' without unused F entries, its kernel dimension is bounded by

    max(0, δ0 − (B−f) + (h k1 − |S_F|)),

where S_F is its actual F-band coordinate set (unchanged by deleting row-u outside F). In particular, since S_F contains the L full rows on F, h k1−|S_F| ≤ h−1+(L_all−L)f. (The harmless h bound may replace h−1; f=0 even simpler with zero overhead.) Subtract from δ0 to get the exact generic projection lower bound

    rank proj_(u,J_full\F) ker(T0|S)
        ≥ min(δ0, max(0,B−f−h+1−(L_all−L)f)).             (R)

For f=0 the actual lower bound is at least min(δ0,B), directly by the single-row removal and rectangle+partial theorem if no hole rows. The displayed conservative form suffices for the bounded F gate.

In particular if δ0≤B−f−h+1−(L_all−L)f the indicated row projection is injective. More generally after imposing D already independent additional coordinate/detector conditions on ker(T0|S), the projection rank on the remaining subspace loses at most D (restriction of domain codim D). Thus when the right side of (R) exceeds D by C0, one can choose C0 new independent coordinate evaluation functionals all in this one fresh row outside F. If δ0 is smaller than the right-side capacity, injection makes this automatic up to the remaining dimension.

For fixed bounded hole count, bounded F, and B−h tending linearly to infinity, this yields grouped finite coordinate selections even when original Δ (hence δ0) grows: only a fixed total number D of residual measurement constraints need be selected. It does not require δ0 itself bounded.

## 3. Fresh low col, avoiding finitely many low rows

Fix v∈J_full and bounded forbidden row set I0. We estimate projection onto column v outside I0 among its available S cells. Delete those allowed coords; let N_v be their number (≥L−|I0| because all full rows have this col). Let F=J_hole\{v}, f=|F|. Split support after deletion into:
- F band, all existing S coords on F, and at most f0=|I0| surviving coords in col v (some may outside S, do not need them);
- rest with F and v columns removed: full rectangle plus at most one partial row, no hole coords.

Enlarge the band to the L_all×f rectangle plus the additional col v on those f0 rows. Choose k1=ceil((L_all f+f0)/h) (if band empty set zero), require k1≤k and the all-rectangle orientation of both enlarged band and rest. The band has expected rank even with the partial col by adding the entire col and permuting the low-row subset while preserving its full rectangle; if f=0 this is simply one partial col and rank ≤h sufficient via generic X. Since its count≤hk1, it is injective under a nonempty open. Separate the two column bands using Y block support as in §2. The rest has expected rank on h×(k−k1) source. Let S_band be actual existing F coords plus the surviving v coords. We may enlarge harmlessly; overhead h k1−|S_band|≤h−1+(L_all−L)f+f0 (or use the literal exact count, which is sharper). Therefore

    rank proj_(available col v outside I0) ker(T0|S)
        ≥ min(δ0, max(0,N_v−h+1−(L_all−L)f−f0)).          (C)

The proof is identical rank-nullity: the kernel of projection is kernel on the reduced support, band injective, rest kernel bounded by excess over its hh capacity.

For fixed bounded F,I0,R_bound and L−h tending linearly to infinity, this gives enough independent coordinate measurements in a prescribed col even after finitely many prior selections, with the same caveat if δ0 small: then projection is injective and any remaining nonzero subspace can supply independent entries. A full-column projection without forbidden rows and without holes also follows directly by deleting that col from the rectangle+partial shape.

## 4. Genericity and intended use

All the above are rank lower bounds on literal support subsets, proved using explicit virtual product-Cauchy matrix specializations and open intersection. For any finite set of specified row/col indices and forbidden subsets satisfying the gates, intersect the nonempty opens, or use the finite union of all bounded subsets in the finite matrix. Thus one common generic T0 obeys all required projection capacities simultaneously. The use of block Y supports is just a witness for each open; the actual compatible primary effective motions can remain freely generic. The standard connected actual graph product map pulls these opens back to the genuine shared physical nodal labels as before. No arbitrary-hole maximal-rank assertion is used.

In particular finite grouped substitute measurements C coordinates in a fresh full row, globally avoiding bounded previously selected alt cols, may be chosen adaptively from the actual virtual residual space; likewise a bounded number of coordinates within a chosen col. If prior detectors are coordinate constraints, their remaining subspace is exactly the corresponding kernel; if arbitrary detector rows, the rank loss bound by their codim still holds. These algebraic slot-selection results only solve the VIRTUAL measurement placement. Actual exceptional owner transverse motion rank and the required multi-scale elimination of shared strip terms must still be demonstrated.