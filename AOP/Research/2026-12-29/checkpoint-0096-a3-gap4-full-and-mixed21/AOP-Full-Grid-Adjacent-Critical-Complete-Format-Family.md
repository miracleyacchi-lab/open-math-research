# Complete critical lower and upper ranks for an unbounded full-grid family via adjacent missing-cell repair

Characteristic-zero mathematical corollary, pending independent audit of common-scalar h-tail extension and counts. This combines the full-grid reverse-core full/partial code witnesses, adjacent missing-cell full/partial code witnesses, and common-scalar arbitrary h-tail blocks. It resolves the issue that the two small core sizes originally had incompatible cluster divisibilities. The actual widths need not be common multiples. No assertion about other complete formats.

## 1. Explicit physical dimensions

Let p≥6. Take p grid vector dimensions all equal 4, one additional binary C factor, one wide A factor of dimension t+2 to be chosen, and finally a last vector dimension d to be constructed. Write
M=4^p, T=3p, a=2M, h=a−T−2.
The actual base product is N=a(t+2), chart dimension S=T+t+2, and q=S+h=a+t. Rank R_h=r=N−q=(a−1)t+a. The adjacent rank r+1 corresponds to h'=h−1, q'=q−1.

Choose an integer q in the real interval
h a(a−2)/(h−1) ≤ q < h a(a−2)/(h−2).
Its length is h a(a−2)/[(h−1)(h−2)]>1, so such integer exists. Put t=q−a. In fact t≥h(h+1): its lower bound is a[h(a−2)/(h−1)−1]=a[h(a−3)+1]/(h−1)>h a≥h(h+3), using a=h+T+2≥h+3. Thus t is large enough for independent small core choices in both layers.

Define ell=floor(h r/q) and d=r−ell. Compute
h r/q = h(a−1)−h a(a−2)/q.
By chosen interval, the ceiling of the final distance term is h−1, hence
ell=h(a−2)+1,   ell mod h=1.
Because r=(a−1)t+a and t huge, d>h. At rank r the affine room is
N d−r(S+d)=h r−q ell∈[0,q−1].
At rank r+1 the room decreases by S+d>q, hence becomes strictly negative. Thus r,r+1 are the actual critical lower and upper ranks of this complete physical Segre (r perfect if lower room zero). The adjacent relation width ell'=r+1−d=ell+1=h(a−2)+2 satisfies
ell' mod(h−1)=T+3,
since h≡1 mod(h−1), a=h+T+2. Here T+3<h−1 for p≥6.

## 2. Lower rank and independent core size modulo h

Use the full-grid reverse core, h=2M−T−2, with t0=L(h+1), 1≤L≤h, L≡t mod h. Then t0≤h(h+1)≤t, and t−t0 divisible by h. It has full h-slot mixed weighted square. For its only needed partial remainder e=1 choose two active core labels at Hamming distance at least3 in the grid over the first A binary index and all p grid axes (use different A index and different coordinates on two B-grid factors). Thus the full-grid partial distance-three-code theorem supplies optimal column-full remainder1 witness for this t0 (its count addendum covers all L≥1; alternatively use generic one-slot ordinary normal-position theorem).

Attach the remaining t−t0 extra A pair slices by the common full-support-scalar h-tail singular extension. It applies because two of the grid axes each dimension4, hence γ=(3/4)^2=9/16>1/2, and all later A labels retain the same scalar s=C∏ grid binary vars. This yields actual weighted full h-block and optimal remainder1 ranks for the full base with marked quotient q=S+h and actual mark count r=N−q (include discarded coordinate pure marks). Generic quotient-rank and label-permutation nonempty opens allow disjoint group use of those witnesses at one common pure tuple. Group ell relation slots into full h blocks and one remainder1 (room sign hr≥ell q ensures enough labels); standard relation-matrix full-column-rank and all-last-marks-nonzero open intersection gives physical last directions. Thus expected independent tangent rank at actual critical lower r is proved.

## 3. Adjacent upper, distance-three code and missing-cell balance

Use the missing-one-cell projected core at h'=h−1. Choose its t0'=L'(h'+1), 1≤L'≤h', L'≡t mod h' (since h'+1≡1), thus t0'≤h'(h'+1)<t. The two removed binary rows of the first A-slice missing coordinate are supplied by actual pure coordinate marks in the product grid basis, not deleted from the physical format. Choose its normalized grid basis products with nonzero designated binary coordinates, in particular in the two dimension4 axes used for the common singular extension. Its balance condition for the T+1 missing-neighbor repair is max(n_a−1)=3≤(T+1)/2, so the Hall matching exists.

Need the upper partial remainder e'=T+3, hence a code of e'+1=T+4 labels in the binary-A-plus-grid graph, pairwise Hamming distance≥3, each distance≥2 from the missing cell. Here there are a=2·4^p grid labels, the forbidden closed-neighborhood size T+2, and a radius-two Hamming ball size at most
V2 = 1+(T+1)+(T+1)^2/2.
Indeed distance2 count equals Σ_{axes i<j}(n_i−1)(n_j−1)≤(T+1)^2/2. Greedy choose a label outside forbidden set, remove all distance≤2 neighbors, repeat. This guarantees at least T+4 chosen labels provided
a−(T+2)≥(T+4)V2.
For p=6, a=8192,T=18 and RHS=4411, left8172. For larger p, the bound polynomial F(p)=(3p+4)[1+(3p+1)+(3p+1)^2/2]+(3p+2) has nonnegative coefficients and degree3, so F(p+1)≤((p+1)/p)^3 F(p)<4F(p) for p≥6, while a quadruples. Hence inequality holds every p≥6. This proves the needed code without assuming algebraic genericity or unverified finite witness. Also e'(T+2)≤h' follows from disjoint neighborhoods (all avoid missing cell).

The adjacent missing-cell core full square and partial code theorem then give full h'-block and optimal row-full remainder e' ranks, for this t0' (all L'≥1 feasible count addendum). Attach remaining t−t0' labels in h'-blocks via the same common-scalar singular extension. Strict γ=9/16>1/2 ensures its restriction rank despite one less core label; the omitted product basis coordinate is outside the singular grid tangent since the two zero support axes have both nonzero corresponding coordinates in that product vector, so the limiting conormal ranks remain valid. Thus the projected upper witness is genuinely inside the same physical base width t+2 as in lower, with q'=S+h' and r+1 marked labels. Group ell' relation slots into full h' blocks and remainder e', using the row-full room inequality h'(r+1)≤ell' q'. Generic opens and physical relation-matrix correction as before. This proves actual upper tangent sum fills.

## 4. Complete format conclusion and what is not claimed

For every integer p≥6 and every integer q in the explicit interval of §1, the resulting physical vector dimensions
(t+2, 4,...,4 (p copies), 2, d)
have both their actual critical ranks established, and hence every secant has expected dimension by tangent monotonicity. All constituent projected constructions act on actual pure factors with discarded pure coordinate marks and simultaneous nonempty opens, not fictitious tangent systems. The two core widths t0 and t0' are chosen separately inside the same actual A factor, so no simultaneous multiple constraint t divisible h(h+1) is imposed. In this family h grows exponentially in T, and t is of order h², giving actual complete high-h formats from the full-grid mechanism rather than simply invoking a tiny h or the wide pooled bound.

This is an infinite complete-format subfamily within the broad AOP conjecture. It does not settle arbitrary d for a fixed base grid, arbitrary dimensions or generic balanced critical ranks. No priority claim, no Lean proof asserted.

## Addendum: strengthen p≥6 to p≥4 by an explicit GF(4) distance-three code

The greedy radius-two bound can be replaced by exact code construction. Index each of the p actual grid axes' four labels by elements of the field GF(4) (purely a combinatorial label system, no change of characteristic for tensor geometry). Let r_c be the least positive integer with (4^{r_c}−1)/3≥p, the number of projective nonzero vector directions in GF(4)^{r_c}. Choose p pairwise nonproportional nonzero columns in that space and form their r_c×p parity-check matrix. Its kernel has cardinality at least 4^{p−r_c}; two different words differ in a nonzero kernel vector, which cannot have weight1 (no zero column) or2 (no proportional columns), hence distance at least3. Translate the kernel by a vector so that it avoids the chosen missing B-grid label; this is possible because the matrix has positive rank and thus has at least two affine cosets. Cardinality and distance unchanged. Put all these code labels in the A1 full slice. They have distance at least2 from the missing A0 cell (the A index differs and B grid label not equal), and pairwise distance≥3 in the full A-binary-plus-grid labels.

For p≥4 one has r_c≤floor(p/2): the inequality (4^{floor(p/2)}−1)/3≥p holds for p=4,5 and persists on adding two to p (the left multiplies by4 and adds1 while p increases by2). Thus 4^{p−r_c}≥4^{ceil(p/2)}≥3p+4=T+4; check p=4,5 directly and again adding two multiplies left by4 while right increases by6. Take any T+4 words in that coset. This is the exact upper code required in §3. All other arithmetic, balance and strict γ checks of the proof hold p≥4 as well (h>T+4 plainly). Hence the complete actual rank theorem of §4 holds for every p≥4, replacing the greedy p≥6 condition. This is a deterministic combinatorial existence proof over GF(4) only for label selection; the geometric tangent-rank proof remains over characteristic zero throughout.