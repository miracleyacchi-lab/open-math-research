# Reverse known-defect theorem: a two-variable infinite marked defective family

This supplies a proven strict upper (not a general exact corank), for use by the actual marked-rank dispatcher. Source dependency: dispatcher package 3ca3e5a15d6140190208b89598396e0257347e37fbab1717d24bebaf55a74044, README ca2b86948e6b68e800fabc206173cb5b0880374673cddc235d111e0174d19138, and audited CP0883 binary all-count proof SHA 1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a. All dimensions below are vector dimensions and all ranks affine.

**Theorem.** Let b=2m+1≥5 odd, and j,l nonnegative integers with 1≤j+l≤floor(m/2). Set w=b−2j, v=b−2l, r=3m+1, s=r−3j−3l. Then the marked profile
  (3,w,v; s; 0,3j,3l)
has expected affine rank 3wv but actual generic rank **at most 3wv−1**. This is a genuine infinite family of marked defects. The result is not an assertion that the actual corank is exactly one in general, and does not classify unlisted profiles.

Every valid profile has w,v odd and ≥m+1≥3; s≥3m+1−3 floor(m/2)>0. All auxiliary counts are nonnegative. Swapping equal factors or permuting axes together with their corresponding aux counts preserves the assertion.

## 1. Known ordinary upper, actual label-compatible reverse rank inequality
Use the nonzero determinant of the odd-square 3b by 3b Koszul flattening, as proved in the source dispatcher's README: each pure rank-one tensor has flattening rank at most 2; 2r=3b−1, so the r-secant is contained in a proper polynomial hypersurface. Nonzeroness follows by taking slices I, D distinct diagonal, P cyclic shift, yielding invertible commutator DP−PD. By Terracini, the generic ordinary tangent-sum rank of (3,b,b;r;0,0,0) is ≤3b²−1.

For any marked parent and pure split, choose a partition of actual ordinary and non-split auxiliary labels; keep all split-axis fiber marks shared. Opposite-side ordinary core marks become split-axis auxiliary fibers in the child, not new independent copies. Each child parameter projection from this common product of label-mark parameters is surjective: the ordinary own-side factor marks and every relevant core label mark are free, and the fiber-own coordinate can be ignored. Thus each child generic-rank open has a nonempty inverse image, and the two inverse images intersect in the irreducible common product. At that split configuration the full tangent and fiber sums decompose as direct sums along the two split subspaces. Therefore actual generic rank obeys R_parent≥R_left+R_right. In particular a proved upper U for the parent and a proved lower L for the true sibling imply target-child upper U−L. This inequality applies at each step with the inherited labels, without imposing any equality of child coordinates across two otherwise independent marks.

## 2. Peel j binary siblings from the second axis
Before peel number p (0≤p<j) the current width is B=b−2p, ordinary count r−3p and auxiliary tuple (0,3p,0). Split B as 2+(B−2), assigning exactly three actual ordinary labels to width2, the rest to residual. All existing B-auxiliary fibers are shared in both children. There are enough ordinary labels because r−3p≥3m+1−3 floor(m/2)>3.

The width2 child, after permuting, is
  (2,3,b; 3; r−3,0,0).
Indeed its split-axis auxiliary count is old 3p plus opposite ordinary count (r−3p)−3 = r−3p−3, equal to r−3. CP0883 binary paired-strip exact formula applies: the two ordinary-plus-other-fiber owner counts are both 3, within 3 and b and neither a singleton. The raw column total is 3(b+3)+2(r−3)=6b+2, so this child's actual rank is full 6b.

The residual has width B−2, ordinary count r−3p−3 and split aux count 3p+3; other counts remain zero. Each step has a proved sibling lower 6b and consumes the previous residual's known upper by the reverse inequality. After j peels the profile (3,w,b; s0=r−3j; 0,3j,0) thus has actual rank ≤3wb−1. Its raw column surplus over ambient is m−2j, because ordinary parent raw surplus is r(2b+1)−3b²=m and every binary sibling absorbs exactly two units of surplus.

## 3. Peel l binary siblings from the third axis
Now s0=(3w−1)/2. At C-peel q (0≤q<l), the current profile is (3,w,b−2q; s0−3q;0,3j,3q). Split C as 2+(b−2q−2). Assign three actual ordinary labels to width2, all original B-auxiliary labels (count3j) to the **residual C side**, and share pre-existing C-fibers (count3q). This is a valid labelled choice, not a redistribution of already used same-split auxiliary counts.

The width2 sibling becomes
  (2,3,w; 3; s0−3,0,0).
Its split-axis count3q+(s0−3q−3)=s0−3, and no assigned B-aux labels remain. Again the binary exact leaf applies with two owner counts equal3, width w≥3; raw column total 3(w+3)+2(s0−3)=6w+2, rank=6w. The residual's ordinary count decreases3, C-aux count increases3, and its B-aux count3j is unchanged. By reverse inequality, after l peels the claimed final profile has rank ≤3wv−1.

The split raw column budgets add exactly: a cross-ordinary contributes widths in the opposite child's split-axis fiber count, and every split-aux count is copied with child widths summing to parent width. Thus final raw surplus is m−2j−2l≥0, and its expected rank equals full ambient 3wv. This also follows by direct expansion of s(1+2+w−1+v−1)+3jw+3lv−3wv. Hence the upper is a genuine expected-dimension defect.

## 4. Exact scope and dispatcher use
The b=5,j=1,l=0 case (3,3,5;4;0,3,0) has independently certified actual lower44 in the sealed dispatcher DAG. Therefore that one profile has corank exactly1 (and its axis permutations). No lower is inferred from the generic rank of the parent, since specializing the parent split only gives a lower for its rank. Neither an unlisted marked profile nor a failed sampled physical transfer is known defective from this theorem. Further splitting for induction should use an alternative profile or a proved actual transfer if a selected child triggers this upper guard. Never assume actual expected child rank in this family.

reverse_guard.py is an exact recognition predicate for the dimension/count family (including permutations). It returns the proved strict upper if the predicates hold, otherwise None. It is a drop-in *upper bound* only; never assign that result as exact lower.
