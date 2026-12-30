# One-hole signed windows: final no-dummy-baseline synthesis and low-C arithmetic

This supersedes the availability λ≥max(P,Q) and preliminary dummy-radial baseline from AOP-TwoMacro-IntegerDensity-OneHole-SignedArithmeticWindows-AllRanks. Rely on the explicit physical HH arbitrary-count submatrix proof AOP-TwoMacro-IntegerDensity-OneHole-HighHigh-NoDummyBaseline-ActualSurjection and the actual LL slot packing lemma. The latter is now independently accepted by root (including C=2 singleton-only); its geometric §2–6 applies directly on mixed source columns, without needing any dummy baseline. The no-dummy HH scalar tree proof awaits secondary review at time of writing.

## Exact arithmetic theorem
Core actual Segre of at least two nontrivial factors, M ambient, C=projective dimension−1≥2. Integers P,Q≥C+1,P+Q=M. Set A=P−1,B=Q−1,L=ceil(CPQ/M),D=CPQ−(L−1)M. Require D≥C. For each λ=L or L−1 define D_λ=CPQ−λM and
 X_λ=(λ−1)(A+B)−C AB.
Require integers 0≤h_R,h_C≤min(C−1,λ−1) and N_h=h_R A+h_C B in signed windows
 λ=L: X_λ+D_λ−C ≤ N_h ≤ X_λ;
 λ=L−1: X_λ ≤ N_h ≤ X_λ+D_λ−C.
No other availability, divisibility, or group-balance restriction. Then for all integral t≥L, the genuine format (fixed core,Qt,Pt) is nondefective at every rank. Critical arithmetic and packet graph identical earlier theorem: r=PQt−λ; t≥L ensures L−1<g(t)<L by D≥C; λ one-hole packets, t−λ complete ones; no occupied LL and every pool disjoint. Universal complete packets as audited.

Every one-hole packet has (λ−1)A+(λ−1)B high target rows and CAB high-high source columns. Allocate h_R complete external low-row target groups to its mixed low-row source, h_C complete low-column groups to its mixed low-col source. All ordinary mixed→high motions into the other groups zero. Therefore other high-target groups see only HH sources, and the new HH theorem attains rank min(CAB, (λ−1−h_R)A+(λ−1−h_C)B) on these actual rows. This demand−source difference is X_λ−N_h. Lower window gives HH column injective (may have spare HH coker rows); upper gives these HH target rows onto (may have spare HH source dimensions). Mixed assigned high groups actual groupwise tests consume h_R or h_C per corresponding mixed cell and are onto. HH columns may also appear in those target groups, but triangular reasoning works: lower HH-target equations force HH component zero, then mixed group tests constrain only their residual; upper choose HH preimage first, mixed high groups second, residual mixed LL third. No need freeze HH kernel under dummy motions.

Residual mixed per-cell dimensions u_R=C−1−h_R,u_C=C−1−h_C. Per low row A_cap=u_R A, per low col B_cap=u_C B. Sum minus2λ = X_λ+D_λ−C−N_h, hence lower nonpositive / upper nonnegative. Same cyclic LL slot packing as prior proof (each source floor(k/2) exclusive + one odd singleton; pair same-side internally and if both parity odd pair final across one shared offset). Actual LL slot lemma §2–6 establishes allocated maximal rank on these genuine mixed-source groupwise kernels. For C=2 the only nonzero residual dim1, each eligible source singleton, high-test deletion number h=0, E dim3 and codim2 pure-basis argument valid as independently checked. LL own-motion variables can affect HH columns' high-target entries, but cannot introduce mixed columns into HH-target groups (they act on mixed sources only into LL). All high rank conditions therefore nonempty opens in the same actual parameter space including dummy-owner variables. LL residual matrix on mixed high-test kernels has fixed other-motion terms A0 plus actual own-motion packing space A1, so a maximal allocated leading homogeneous minor of A1 ensures nonzero polynomial for A0+A1; simultaneous with HH rank opens. Lower kernel vanishes after HH then mixed high then LL checks; upper successive preimages cover HH groups, mixed groups and LL. No requirement of zero A0 or invariant HH kernel. Full actual Schur rank and critical subset/extension yield theorem.

## Small core explicit arithmetic (not numeric tangent witness)
All genuine nontrivial factors have vector dims≥2. For C=2 the sum of (dims−1) equals3; partitions into ≥2 positives give core product M=6 or8. For C=3 sum=4 gives M=8,9,12,16. For C=4 sum=5 gives M=10,12,16,18,24,32. Interchange P,Q so P≤Q. For C=2 and3, every admissible P,Q≥C+1,P+Q=M satisfies D≥C and signed windows. Below give literal valid h pairs (lower then upper). Verify via N_h=h_R(P−1)+h_C(Q−1) and displayed formulas; no rank sweeps.

| C | M | P | Q | L | D | lower h_R,h_C | upper h_R,h_C |
|---|---|---|---|---|---|---|---|
|2|6|3|3|3|6|0,0|0,0|
|2|8|3|5|4|6|0,0|0,0|
|2|8|4|4|4|8|0,0|0,0|
|3|8|4|4|6|8|0,0|0,0|
|3|9|4|5|7|6|0,0|0,0|
|3|12|4|8|8|12|0,1|0,0|
|3|12|5|7|9|9|0,1|0,0|
|3|12|6|6|9|12|0,1|0,0|
|3|16|4|12|9|16|0,1|0,0|
|3|16|5|11|11|5|0,1|2,0|
|3|16|6|10|12|4|0,1|1,0|
|3|16|7|9|12|13|0,1|0,0|
|3|16|8|8|12|16|0,1|0,0|

Thus all eligible actual fixed cores C=2,3 at this normalized density seam covered without finite physical rank certificates. For C=4 only D<C obstruction occurs at M=18,P=7,Q=11 in the simple arithmetic list (not claimed here as solved); other values satisfy both windows, can append a literal table if useful. Arbitrary larger C may fail one or both arithmetic windows. Equal P=Q all C≥2 also covered: C≥3 by previous signed-window equal-slope arithmetic, C=2 by two table entries. Remaining D<C and primitive unequal-window gaps are genuine tasks, not infeasible mathematical formats.
