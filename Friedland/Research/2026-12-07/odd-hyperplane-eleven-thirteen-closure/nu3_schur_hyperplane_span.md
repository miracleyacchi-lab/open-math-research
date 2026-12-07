# A hyperplane stabilizer proves actual Schur-family span for the opposite odd parity

2026-12-07 JST. This is a paper proof about actual common mixed factors and unrestricted pure first bases. It extends the `nu=1` family-spanning argument to a `nu=3` regime in which the number of marks exceeds the core width. It does not establish three new independent rows from every head block.

## 1. Statement

Let

\[
u\ge2,\qquad a=4u+3,\qquad h=2u+2,\qquad
k=3u+3,\qquad \nu=2h-a+2=3.
\]

Use the actual width-two head/core construction and strip elimination of `geometry/EXTENDED_CORE_BORDER_AND_SCHUR.md` from `/workspace/scratch/9c352440dddf/odd_cont_20261207`. The pure first factors in each block may form an arbitrary basis of the first space. There are `k` shared mixed core points. After their core arms, the generic fixed core conormal has dimension

\[
Z=a(h^2-k)-2k(h-1)=16u^3+20u^2+u-3.
\tag{1}
\]

Each head block has `3a` free strip parameters. Its `4k=3a+3` mixed head rows are generically injective on those parameters and leave three actual Schur rows on this fixed core space `K`.

**Theorem.** For common mixed points in a nonempty open of their unrestricted parameter space, the union of the actual one-block Schur row spaces spans `K*` as the pure block factors vary. All blocks retain the same mixed points.

Consequently, there is full original tangent span at

\[
m=h+2q,\qquad r=aq+k,\qquad q\ge Z.
\tag{2}
\]

The count `r` in (2) equals the expected generic rank. The safe onset is

\[
m\ge h+2Z=32u^3+40u^2+4u-4,
\qquad m\equiv h\pmod2.
\tag{3}
\]

No statement of stack rank `min(3q,Z)` or filling at `q>=ceil(Z/3)` is made.

Section 8 strengthens the safe bound to `q>=Z-2` by exhibiting one actual block with three independent Schur rows. It still makes no three-per-block assertion for subsequent blocks.

## 2. A tensor lemma for pointwise hyperplane stabilizers

Let `A,B,C` be finite-dimensional complex vector spaces and let `alpha,beta,chi` be nonzero covectors. Put `H_A=ker(alpha)`, and similarly for `B,C`. Suppose a nonzero linear subspace

\[
N\subseteq A^*\otimes B^*\otimes C^*
\]

is invariant under the three groups of invertible linear maps fixing `H_A,H_B,H_C` pointwise. Then

\[
\alpha\otimes\beta\otimes\chi\in N.
\tag{4}
\]

Here invariance may use pullback or inverse pullback; the two groups of operators are the same.

**Proof.** Choose `e` in `A` with `alpha(e)=1`. For `v in H_A`, let `g_v` fix `H_A` pointwise and send `e` to `e+v`. Then

\[
(g_v^*-I)F=\alpha\otimes F(v,-,-).
\tag{5}
\]

If some `v in H_A` gives a nonzero contraction, (5) yields a nonzero tensor `alpha tensor G` in `N`. If every such contraction vanishes, the original nonzero `F` is already of the form `alpha tensor G`, because `A/H_A` has dimension one. Repeat the argument in `B`, then in `C`. The resulting nonzero scalar multiple of `alpha tensor beta tensor chi` lies in `N`, and scalar closure gives (4). This covers tensors supported on any marked first-factor wings as well as those in an unmarked complement. No torus, basis-monomial decomposition, or independence of the long-factor lists is needed. QED.

## 3. Generic core dimension survives the hyperplane restriction

Fix `alpha,beta,chi` and constrain the shared actual marks by

\[
x_l\in H_A,\qquad y_l\in H_B,\qquad z_l\in H_C,
\qquad 1\le l\le k.
\tag{6}
\]

This parameter space is irreducible. The `x_l` may be independent, since `k<=a-1`. The products `p_l=y_l tensor z_l` may be independent, since `k<=(h-1)^2`.

More strongly, for generic marks in (6), the span `L=<p_1,...,p_k>` meets the ordinary full `h`-square matrix tangent

\[
T_l=B\otimes z_l+y_l\otimes C
\]

in exactly the radial line `<p_l>`. Indeed all products lie in `H_B tensor H_C`. Projecting this subspace modulo `T_l` identifies its image with

\[
(H_B/\langle y_l\rangle)\otimes
(H_C/\langle z_l\rangle),
\]

which has dimension `(h-2)^2`. The other `k-1` generic product images are independent whenever

\[
k-1=3u+2\le4u^2=(h-2)^2.
\tag{7}
\]

For each fixed label, nonemptiness follows by choosing distinct product-basis images in that quotient; all finitely many label conditions coexist by irreducibility. Inequality (7) holds for every `u>=2`.

Thus the scalar core after all mixed first arms has dimension `h^2-k`. Each mixed long-arm pair contributes exactly `2h-2` dimensions modulo the first arms. Independent actual first factors `x_l` make those contributions a direct sum. The dimension of `K` is exactly (1), even though `k>h` and every mixed long factor lies in a proper hyperplane.

This is the essential difference from attempting to normalize `k` independent long-factor vectors when `k>h`: such independent lists are neither available nor needed.

## 4. A detector in the same restricted parameter space

Write

\[
s=h-1=2u+1,\qquad a=2s+1.
\]

Use the universal odd-border specialization from the extended-core note. Choose distinct positive head nodes `t_i`, set `s_i=t_i^2`, and take core coordinates consisting of `s-1` reserved coordinates, a star coordinate, and an extra coordinate `E`. Set

\[
Z_i=(t_i^3,t_i^4,\ldots,t_i^{s+1};\ t_i;\ 0),
\]

\[
Y_i=(t_i^{s+1},t_i^{s+2},\ldots,t_i^{2s-1};\ t_i^3;\ 0).
\tag{8}
\]

Partition the `a` pure first-coordinate slices into `u` groups of four and one group of three. For each group of four, use three actual mixed points:

- one with `y=z=star` and `x` the sum of all four slice vectors;
- one with `y=z=E` and `x` the sum of the first two slice vectors;
- one with `y=z=E` and `x` the sum of the last two slice vectors.

For the group of three, use the analogous star point, an `E` point on the first pair, and an `E` point on the last single slice. This uses exactly `3u+3=k` mixed points.

The homogeneous strip variables in each first slice are

\[
v_i=p_i(\mathrm{star}),\quad p_i(E),\quad q_i(E),
\qquad q_i(\mathrm{star})=t_i^{-3}v_i.
\tag{9}
\]

The star point gives columns `(1,t_i,t_i^{-3},t_i^{-1})` on its group's `v_i`; any group of at most four has full column rank at distinct positive nodes. Each `E` pair has four independent rows on its four `p(E),q(E)` variables because the two `t_i` and the two `t_i^2` are distinct. The final single slice has two independent rows on its two such variables. Hence all `3a` homogeneous strip variables are killed. The total surplus is three rows: one from the star triple and two from the final `E` single.

Give the three-group nodes `(1,2,3)`. Let `alpha` have values `(1,-1,0)` on those first slices and zero on every other slice. Let `beta` select the `Y` reserved coordinate of exponent `s+1`, and let `chi` select the `Z` reserved coordinate of exponent four. All mixed first vectors annihilate `alpha`, including the two `E` vectors in the three-group. Both mixed long vectors are star or `E`, so they annihilate `beta,chi`. Thus this is an actual specialization inside (6), and

\[
F_0=\alpha\otimes\beta\otimes\chi
\]

annihilates all mixed core arms.

The divided-difference computation in `geometry/NU1_SCHUR_FAMILY_SPAN.md` applies with its core-width symbol replaced by `s`. The extra `E` coordinates in (8) vanish and do not enter the radial equations. Its polynomial-degree condition holds because `s>=5`. Explicitly, the relevant functional gives

\[
\ell_i(D_iX^{s+1}D_iX^4)=t_i^{s+3},
\]

so the exact inhomogeneous starred relation is

\[
q_i(\mathrm{star})=t_i^{-3}v_i+\alpha_i t_i^s.
\tag{10}
\]

All core-tail corrections in the mixed head equations vanish for this detector because both `beta` and `chi` vanish on star and `E`. They are present in the general equations and have only been specialized to zero here.

For the star triple, the left null vector

\[
(-60/11,\ 1,\ -36/11,\ 85/11)
\]

cancels every homogeneous `v_i`. On (10), the resulting Schur evaluation is

\[
\frac{49-304\,2^s}{11}\ne0.
\tag{11}
\]

The `E` strip variables occur in separate rows and cannot repair this obstruction. Hence the full homogeneous strip matrix has rank `3a`, and adjoining the inhomogeneous column of `F_0` increases the rank.

The corresponding nonzero minors are polynomial open conditions after denominators are cleared. Therefore they coexist, **inside the same irreducible restricted parameter space (6)**, with the independent-first-factor and exact-core-dimension opens from Section 3. This produces fixed common marks `P` with `dim K=Z` and an actual one-block detector of `F_0`.

## 5. The invariant common kernel vanishes

Fix these marks `P`. Let `N` be the intersection, inside `K`, of the kernels of all actual one-block Schur maps on the full invariant rank open. Equivalently, `F in N` if it admits a conormal completion for every admissible pure block. This is intrinsic and independent of the minor chart used to write the Schur maps.

Every invertible linear map fixing `H_A,H_B,H_C` pointwise fixes all mixed factors `P`. Extended by the identity on the two head coordinates, the long-factor maps preserve the full pure-block family. The first-factor map also preserves the family because arbitrary first bases are permitted. Transporting a conormal completion shows that `N` is invariant under these three groups.

If `N` were nonzero, the lemma of Section 2 would put `F_0` in `N`. Section 4 detects `F_0`, a contradiction. Thus `N=0`, which is exactly the claim that the actual Schur-family rows span `K*` for this fixed set of common marks.

The proof uses a special but dimensionally generic common-mark family only to establish existence. Choose a finite list of `Z` actual blocks and one row from each that give rank `Z`. Together with the nonzero core and strip minors, the resulting stack determinant is nonzero on the unrestricted actual parameter space. Keeping those finitely many block coordinates fixed, it remains nonzero for marks in a nonempty unrestricted open. This proves the stated generic-common-mark theorem, without assuming that the restricted hyperplane family itself is dense in the unrestricted mark space.

## 6. Stacking and exact expected count

For fixed common marks with family span, select one independent row from each new head block until `Z` rows have been selected. Every head block has independent pure parameters. This constructs a nonzero rank-`Z` stack minor for `q>=Z`.

The cross-head reconstruction conditions from the extended-core proof are finitely many nonempty commutator-determinant opens on that same irreducible pure-parameter product. They depend on the arbitrary first bases and head slopes, not on the shared mixed factors. Hence they coexist with the stack and strip minors. The result is a full span for the original literal three-arm tangent matrix.

At `m=h+2q,r=aq+k`, the exact parameter slack is

\[
\sigma=r(a+2m-2)-am^2=3q-Z.
\]

For `q>=Z`, it is nonnegative, and

\[
3q-Z<4q+8u+5=a+2m-2.
\]

Thus `r=ceil(am^2/(a+2m-2))`. The standard nonzero maximal-minor argument gives bounded integral factors with the original degree bound `2am^2`.

## 7. Precise scope and obstruction to copying the argument at a=7

This theorem establishes family span and a safe `q>=Z` tail for `a=3 mod4,a>=11`. It does not establish arbitrary odd-axis anchors, the optimal `3q` rank law, general rectangles, or a Lean proof.

For `u=1,a=7,h=4,k=6`, inequality (7) fails: `k-1=5>(h-2)^2=4`. With all mixed long factors constrained to hyperplanes, `L intersect T_l` necessarily has dimension at least two. Consequently each mixed core long-arm contribution loses at least one dimension relative to `2h-2`, and the fixed core dimension is at least `40`, whereas the unrestricted generic formula gives `Z=34`. That specialization cannot be used as a rank-`Z` witness. This is an explicit obstruction to this proof method at `a=7`, not a defectivity assertion about that format.

For the same reason, the generic-core-dimension calculation is essential: one cannot claim a full unrestricted rank merely from a family-span argument conducted on marks whose core rank has dropped.

## Source status

Inputs read in full: `geometry/EXTENDED_CORE_BORDER_AND_SCHUR.md`, `geometry/NU1_SCHUR_FAMILY_SPAN.md`, and its independent audit `literature/NU1_SCHUR_FAMILY_AUDIT.md`, all in `/workspace/scratch/9c352440dddf/odd_cont_20261207`. The strip equations, width-two border witness, cross-head reconstruction, and the scalar divided-difference identity are inherited. The new ingredients are the pointwise-hyperplane stabilizer lemma, the dimension-preserving restricted-mark argument for `k>h`, and their application to the actual `nu=3` Schur family. No literature-priority claim is made.

## 8. Three independent rows in one block and a four-width improvement

The last three-slice gadget can be strengthened. Keep nodes `1,2,3`, but replace the covector values by

\[
(\alpha_1,\alpha_2,\alpha_3)=(1,1,-2).
\]

The star mark keeps first vector `(1,1,1)`. Replace the two `E` marks' first vectors by

\[
x_P=(1,-1,0),\qquad x_Q=(2,0,1).
\tag{12}
\]

Both lie in `ker(alpha)`, and the star vector is `-x_P+x_Q`. The other four-slice groups are unchanged.

For the three `p(E)` variables the four coefficient rows are

\[
(1,-1,0),\quad(1,-2,0),\quad(2,0,1),\quad(2,0,3).
\]

They have rank three and left null vector `(8,-4,-3,1)`. For the three `q(E)` variables the four coefficient rows are

\[
(1,-1,0),\quad(1,-4,0),\quad(2,0,1),\quad(2,0,9).
\]

They have rank three and left null vector `(64,-16,-27,3)`. The star triple still has rank three. Thus the same homogeneous full-strip rank holds, and its three surplus rows may be taken separately from the star, `p(E)`, and `q(E)` equations.

Let `eta_B,eta_C` denote the extra-coordinate covectors on the two long core spaces. The following three tensors lie in the common mixed core conormal throughout the restricted parameter space (6):

\[
F_0=\alpha\otimes\beta\otimes\chi,\qquad
F_C=\alpha\otimes\beta\otimes\eta_C,\qquad
F_B=\alpha\otimes\eta_B\otimes\chi.
\tag{13}
\]

For `F_C`, the mixed first arms vanish because `beta(y_l)=0`, and the two mixed long arms vanish because `alpha(x_l)=0`. For `F_B`, use `chi(z_l)=0` and `alpha(x_l)=0`. This remains true after any kernel-preserving perturbation; it is not a property only of the special star/extra marks.

At the displayed specialization, `Y_i(E)=Z_i(E)=0`, so both `F_C,F_B` have zero radial inhomogeneous columns. Their star equations also have zero inhomogeneous terms. The three Schur rows evaluate on `(F_0,F_C,F_B)` diagonally, with entries

\[
v_0=\frac{49+304\,2^s-1458\,3^s}{11},
\]

\[
v_C=4\,2^{s+1}-2\,3^{s+1}-2,
\qquad v_B=-240.
\tag{14}
\]

For `v_0`, apply the star left null vector from Section 4 to the new alpha values. For `v_C`, only the second and fourth `p(E)` rows have corrections, equal to `1-2^{s+1}` and `2-2*3^{s+1}`. Their left-null combination is

\[
-4(1-2^{s+1})+(2-2\,3^{s+1})=v_C.
\]

For `v_B`, the corresponding `q(E)` corrections are `1-2^4=-15` and `2-2*3^4=-160`; hence the left-null combination is `-16*(-15)+3*(-160)=-240`.

All three values are nonzero. The first is negative because `1458*3^s>304*2^s+49`. For the second, strict convexity of `x^(s+1)` at `1,2,3` gives `3^(s+1)+1>2*2^(s+1)`, so `v_C<0`.

Therefore the homogeneous strip matrix augmented by these three actual core columns has rank `3a+3`. This is a nonzero minor on the same restricted parameter space, and it coexists there with the exact-core-dimension and independent-first-vector opens. Its `F_0` detector also supplies Section 5's family-span proof with this choice of alpha. Thus one can choose **the same fixed marks** for which the family spans `K*` and one block has three independent rows.

Begin with those three rows from one block, then select one new independent row from each further block using family span. After `q` blocks the guaranteed rank is at least `min(q+2,Z)` for `q>=1`. This proves full span for

\[
q\ge Z-2,\qquad
m\ge h+2Z-4=32u^3+40u^2+4u-8,
\qquad m\equiv h\pmod2.
\tag{15}
\]

Since `Z>=207`, the slack at `q=Z-2` is `2Z-6>=0`; the upper slack bound from Section 6 is unchanged. The constructed rank is still exactly the expected one. This is a four-width improvement over (3), and a uniform three-row witness, but it remains a one-new-row guarantee after the first block. It does not prove the optimal joint-rank assertion.

## 9. Both parity classes from the improved onset

Combine Section 8 with the already proved literal width-one theorem in `odd_cont_20261207/PROOF.md`, Section 2. Put `s=(a-1)/2=2u+1`. That theorem says that an old full span at width `m` and count `r` extends to width `m+1` and count `r+s+1` provided

\[
r\ge s\bigl(m-\lfloor s/2\rfloor\bigr).
\tag{16}
\]

At the present even widths `m=h+2q`, `r=aq+k`, the surplus in (16) is exactly

\[
q-2u^2-2u+1.
\]

For `q>=Z-2`, this is positive: its value at the first endpoint is `16u^3+18u^2-u-4>0`.

The width-one construction adds `s+1=h` points. Its new slack is

\[
\sigma_{\rm next}
=(r+h)(a+2m)-a(m+1)^2
=5q-Z+4u+5.
\tag{17}
\]

It is nonnegative throughout the range in use. The new denominator is `4q+8u+7`, and the exact strict upper gate is

\[
\sigma_{\rm next}<4q+8u+7
\quad\Longleftrightarrow\quad q\le Z+4u+1
\tag{18}
\]

for integral `q`. Thus width-one growth gives all the next odd widths for

\[
Z-2\le q\le Z+4u+1.
\]

Let the previously proved odd-grid endpoint be

\[
M=(a-2)\frac{a(a-2)-1}{2}
=32u^3+40u^2+12u+1.
\]

The last odd width supplied by (18) is `M-2`, and the next odd width is `M`, already covered by the odd grid and its width-two continuation. Consequently, with

\[
L=h+2Z-4=32u^3+40u^2+4u-8=M-2a-3,
\tag{19}
\]

there is full literal tangent span at the expected count for **every integer width `m>=L`**, in both parity classes, for every `a=4u+3,u>=2`. The odd bridge is finite for each axis and its endpoint is exact; no ceiling overcount is used beyond the gate (18).

The first examples are `a=11: L=416, M=441`, `a=15: L=1228, M=1261`, and `a=19: L=2696, M=2737`. These are sufficient onsets from this theorem, not claims of novelty versus every previously established subfamily or of optimal possible onsets.
