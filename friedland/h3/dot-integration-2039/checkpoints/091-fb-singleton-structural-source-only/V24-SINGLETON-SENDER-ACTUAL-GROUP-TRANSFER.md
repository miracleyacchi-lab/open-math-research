# Structural original V.4 ordered-pair proof for actual singleton senders

This is a replacement of redundant local numerical checks only. No whole FB,
FA, or native common-dx bank claim. It applies to the original augmented
formula A0 X + Y B + sum λ_i C_i on its genuine physical product data.

Let k be the number of marked A rows, a dimension of A, and an UNMARKED
singleton source B block. Its ordinary label count is N=a−g_s, where g_s
is its quotient height. The free columns in that block are precisely the
a−k unmarked A rows. Assume N≥a−k and write d=N−(a−k)=k−g_s. If d=0,
choose y=1 and put these N source X vectors on distinct free coordinates;
A0 is identity, so arbitrary receiver target is already attained by A0 X.
Independent actual receiver coordinate radials can be chosen separately.

If the source and receiver are the SAME singleton physical block, set y=1
for all ordinary labels. Every ordinary A velocity is the genuine ambient
row delta_l times e_i, so those velocities alone span the full local output.
The same physical data are used on both sides. No separate receiver tuple.

For DISTINCT blocks and d≥1, receiver width m, quotient height g≥1, put
T=ceil(g/m). Sufficient conditions
  d*T≤N, T−1≤a−k, k≥max(2,d).
The receiver may be marked or unmarked. Select one of the marked A rows
DIFFERENT from the receiver fixed mark if one exists, plus T−1 free A
rows. Denote these T actual A coordinates by J⊔{star}, |J|=T−1. This is
possible because k≥2; for an unmarked receiver any marked coordinate works.

Partition the source labels into d disjoint groups of T labels each plus
N−dT leftover labels. Index a group by g0..d−1, with T labels J⊔{last}.
J0 is the d×N actual summation map (one per own group, zero elsewhere).
It is onto. Choose the true free X columns, one for every tail A coordinate,
as the following basis of ker J0:
- for every j∈J, common column c_j := Σ_g(e_(g,j)−e_(g,last));
- for each g≠g0 and j∈J, e_(g,j)−e_(g,last);
- coordinate columns for all leftover labels.
Their count is (T−1)+(d−1)(T−1)+(N−dT)=N−d=a−k. They are a basis:
for a vector z whose group sums vanish, use coefficient z_(g0,j) on c_j,
z_(g,j)−z_(g0,j) on group g≠g0 columns, and z_leftover on leftover columns.
Every non-last and leftover coordinate then matches, and group-sum zero
matches each last coordinate. Independent follows by inspecting first
non-last group g0, then others, then leftovers. Put c_j on the chosen T−1
free A coordinates. Put y=1 for every source ordinary label. Thus the actual
source free-cell product matrix equals A0 with range ker J0 (not a synthetic
coefficient matrix).

Put the chosen marked X coordinate star equal to 1 on each last group
label and 0 otherwise. All source X rows projected to J⊔{star} are
  X_(g,j)|J⊔star = e_j,
  X_(g,last)|J⊔star = −Σ_(j∈J)e_j+e_star.
These T actual projected source rows form an invertible matrix per group.
Optional full source radial rank at this witness: use d−1 distinct other
marked X columns with coordinate vector e_(g,last) for g≠g0. Their
J0 images together with the all-ones star column are a basis of K^d,
so all N source product rows independent. There are d≤k marked coordinates.
This does not alter selected T source coordinates. In any case the separate
common-open proof may use an independent radial-rank sample.

Choose the receiver quotient map F to be coordinate projection onto ANY g
of the T*m actual cells of these T A rows and receiver B columns. The fixed
receiver mark (if present) lies outside this set by choice of star and
because the other chosen rows are free. Choose all actual receiver product
radials as the complementary coordinate cells, except the already fixed
mark. These are exactly the correct number and all independent, and their
row span is ker F. F is onto. Source and receiver are distinct blocks and
have independent ordinary product parameters; no mismatch of same marks.

For a desired d×g residual matrix R, pad its g receiver coordinates by zero
on the other T*m cells. For each group g and each receiver B coordinate b,
write padded values R_(g,j,b), R_(g,star,b). Use ONLY genuine ordinary B
velocities at source labels:
  λ_(g,last,b) = R_(g,star,b),
  λ_(g,j,b) = R_(g,j,b)+R_(g,star,b),
  λ_leftover,b = 0.
Their source derivative is the literal row delta_l; J0 sends every label
of group g to e_g, leftovers zero. The receiver vector is the literal
F(X_l⊗f_b). The displayed inverse therefore realizes arbitrary R by
Σ_l,b λ_l,b(J0 δ_l)⊗F(X_l⊗f_b). No private arm corrections needed.

To finish full ambient augmented surjectivity, the real A0 image is ker J0,
the real receiver radial row span is ker F, F onto, and the projected sum
of actual corrections is onto. Apply the previously accepted exact generic
FBIntegerAugmentation quotient elimination with these actual matrices. The
optional source full rank is irrelevant to local surjectivity, but genuine
full radial ranks for all blocks are available from coordinate product
samples and the approved actual finite common-open lemma.

## Exact original last3 types

Frozen literal original ledger SHA fbb98e75321760263c14ddcbe185b82a8ee16e3041beec1d52339dd483ab3858.
All source singleton types in that ledger satisfy the structural proof.

| pair id | a | g_s | N | d | receiver (m,g) | T | dT | rule |
|---|---:|---:|---:|---:|---|---:|---:|---|
|3|25|5|20|1|(4,28)|7|7|distinct groups|
|4|25|5|20|1|(1,5)|5|5|same physical singleton; already Lean accepted, do not rerun|
|6|25|6|19|0|(4,28)|7|0|full free source|
|7|25|6|19|0|(1,6)|6|0|same singleton or full free|
|12|27|3|24|3|(4,29)|8|24|distinct groups, equality in resource gate|
|13|27|3|24|3|(1,3)|3|9|same singleton|
|14|27|3|24|3|(1,3)|3|9|distinct groups|
|15|27|3|24|3|(1,4)|4|12|distinct groups|
|16|27|4|23|2|(4,29)|8|16|distinct groups|
|17|27|4|23|2|(1,3)|3|6|distinct groups|
|18|27|4|23|2|(1,4)|4|8|same singleton|

All use k=6, T−1≤7≤a−k, d≤3≤6. Remaining marked-source types 0,1,5,8,9,10,11
still need their exact fixed certificate proofs; marked-source pair2 is
already Lean accepted. No need to recompute any accepted pair or perform
new rank search. This note is a mathematical structural proof candidate;
its actual reindexing and generic implementation must pass independent
math review and strict/type/kernel before formal substitution.
