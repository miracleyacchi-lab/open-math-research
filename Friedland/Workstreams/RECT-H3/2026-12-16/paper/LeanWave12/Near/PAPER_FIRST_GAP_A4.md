# A triangular proof of the four-row first gap

**M (paper proof); not a claim of complete Lean formalization.**
Let b≥4, c=b+3=L(4,b)+1, and r=2b+1. Then the genuine rank-one
tangent rows at r labels span C^(4bc). The expected rank is r:
the two critical products differ by 5 and 2b, respectively,
since (2b+1)(2b+5)=4b(b+3)+5 and 2b(2b+5)=4b(b+3)−2b.

Write the first space as G⊕H with bases g0,g1 and h0,h1.
For the b labels I indexed by middle coordinates p, take first
factor g1+λ_p g0, middle factor e_p, and third factor z_p=e_p in
C_I=C^b inside C=C_I⊕C^3. Fix pairwise distinct λ_p.
There are b+1 further labels J, called rows below; use first factors
h0+s_i h1+v_i g0 with distinct s_i, middle factors Y_i satisfying
∑_i Y_i=0, and third factors Z_i. The third quotients Z_i mod C_I
are prescribed marks ζ_i in C^3 below. We work with the literal
trilinear form F of a putative conormal.

## Exact triangular reduction, no limiting argument

The B- and C-arms of the I labels force all G-contractions to
vanish at C_I: subtract the B-arm at label p in direction e_q from
the C-arm at q in direction z_p. For q≠p the difference is
(λ_q−λ_p)F(g0,e_q,z_p)=0; for q=p the A-arm gives the same
vanishing. The B-arm then gives the g1 part. The C-arm of I
label p, at an arbitrary third direction, gives
F(g1,e_p,−)=−λ_p F(g0,e_p,−).

Write f_t(p)=F(g0,e_p,e'_t) on the three complementary third
basis vectors. At J label i the two ordinary transverse A-arms
are Y_i·f_ζ_i=0 and (λY_i)·f_ζ_i=0. Another actual relation is
D_i·f_ζ_i=0, where
D_i = ∑_j [(v_j−v_i)/(s_j−s_i)]Y_j with the diagonal term omitted.
Indeed the difference of the C-arm at j in direction Z_i and the
B-arm at i in direction Y_j annihilates F; divide by s_j−s_i
for j≠i, then sum and use the A-arm at i for the diagonal H term.
The h1 contributions cancel exactly by ∑Y_i=0. No jet or
perturbation limit is needed. This is the identity formalized
in ExactVelocity.lean.

Thus it suffices for the indicated equations on f_0,f_1,f_2
to have zero kernel. After killing G, the J constraints are
pure H. If the Y_i span the middle space, the same planar
difference argument forces F_H to vanish on the span of the
Z_i, in addition to all the J C-arm radial tests.

## G tests when b=0 or 2 mod 3

For b=3q take q labels of each of the three marks and one
wasted label. For b=3q+2 take q+1 labels of each mark (no waste).
For each mark separately let t be its number of labels, so
b−2t≤t. Choose t disjoint pairs of middle coordinates and for
the t labels specialize Y_i=e_{p_i}+e_{q_i}. The two ordinary
tests kill these 2t coordinates because their λ-values differ.
Of the b+1−t other labels designate a spare *. Use the other
b−t labels to complete the t independent Y_i to a middle
basis, using separate coordinate vectors for the b−2t untouched
coordinates. Take Y_* minus the sum of those basis vectors.
Set v_i=1 just at the t marks being tested and zero elsewhere.
Modulo the 2t coordinates already killed, the divided difference
on an untouched coordinate whose basis label is j is
−[1/(s_j−s_i)−1/(s_*−s_i)]. Multiplying rows by s_*−s_i
turns this into a Cauchy matrix after scaling columns by
s_*−s_j. All nodes are distinct and the column count is ≤t.
The centered Cauchy lemma proves full rank. This witness can be
chosen separately for each mark without imposing three different
middle bases: the tests are nonempty determinant opens on the
same affine family ∑Y_i=0 and arbitrary v_i, and meet there.

## The mixed third mark when b=3q+1

Here q≥1. Write the middle coordinates as A_i,B_i,C_i for
i=1,…,q and D. There are q regular labels for each mark
e'_0,e'_1,e'_2, one extra label e with mark e'_0+e'_1, and a
spare * with mark e'_2.

For the *joint* 0/1 test, specialize the regular middle vectors
in the three groups to e_A+e_B, e_B+e_C, e_C+e_A, respectively.
Take Y_e=e_D+εe_{C_i}, Y_*=-∑_{j≠*}Y_j. Choose velocities
v0=v1=ve=1 and v2=v*=0. The ordinary tests clear A⊕B for
mark 0 and B⊕C for mark 1. On the remaining q non-D
coordinates the regular derivative tests are square Cauchy
matrices plus terms with denominator s_*−s_j. Choose s_*
distinct and of sufficiently large absolute value; both
q-by-q blocks at ε=0 are invertible, and remain so for ε
near zero. This choice is valid with the other s_j fixed
distinct. Thus each residual is a line normalized by its D
coordinate being 1. The first line at ε=0 has some nonzero
C-coordinate because the D-coefficient of the derivative
row is 1/(s_*−s_j)≠0. Pick that i. If its C_i-component
at ε is u_i(ε), the two ordinary equations at e have matrix
with rows (1+εu_i(ε),1) and
(λ_D+ελ_{C_i}u_i(ε),λ_D) on the two residual lines.
Its determinant is ε(λ_D−λ_{C_i})u_i(ε), nonzero for a
suitable nonzero ε. This proves a nonempty joint rank open.

Test mark 2 independently on the same family. For its q
regular labels use e_C+e_A, give the q B-coordinates to a
different regular group as basis vectors, and to the remaining
q regular labels give e_A. This completes a basis on A⊕B⊕C.
Choose Y_e=e_D−∑e_B, and Y_*=-∑_{j≠*}Y_j. Put velocity 1
on the tested regular group and on e and 0 elsewhere.
Ordinary tests clear C and A; the ordinary e'_2 test at *
then kills D because Y_* has no B-component. The terms
of e and * contribute zero to the remaining derivative system,
and the square Cauchy matrix on B clears it. The joint 0/1
test and this mark-2 test therefore hold on a common open
with the same fixed marks and slopes.

## H tests and final grid

Choose disjoint pairs of middle coordinates, one unpaired
coordinate if b is odd. Let P:C→C² send the first I
coordinate of each pair to e'_0 and the second to e'_1, and
the unpaired one (if any) to e'_0; send the last 3 coordinates
to zero. Thus the kernel has a basis of b−2 differences of
the I coordinates (subtract a representative of their color)
and the last three basis vectors. Realize all prescribed
marks ζ_i with independent Z_i spanning ker P: choose one
regular label of each mark as the corresponding last-axis
basis vector, and add a distinct kernel difference to the
prescribed mark at each remaining label. This construction
does not vary the G test.

For the H rank test put e_p+e_q and e_p−e_q on two J
labels for each pair {p,q}. With b even these use b labels
and the spare is minus their sum. With b odd give an
additional J label to the unpaired coordinate as its unit
vector, and the final spare is again minus the sum.
The first b vectors span the middle space. After annihilating
the Z_i, express F_H as a bilinear form in the H and middle
variables with 2-component third input Pz. For third
coordinate 0, the actual ordinary A-arms at I label p kill
the two components at p; the two J radial equations of its
pair then kill both H components at q because the J
slopes are distinct. The second third coordinate interchanges
p and q. In the odd case the ordinary radial equation at the
unpaired label and the spare radial equation kill the unpaired
coordinate in both third slots (all paired components already
vanish, and their first slopes are distinct). Thus the H rank
test and Y spanning both hold at this point. Their polynomial
opens meet the G rank opens on the original shared Y,v
parameter family. The conormal is zero on both planes, so the
literal tangent matrix is onto. The existing integer-grid
bridge now applies.

The checked Lean artifacts of this wave implement several
genuine algebraic pieces and the fixed dimensions b=10,11,12
separately. The entire common-open assembly above still needs
formalization. The fixed finite checks are not used in the
unbounded paper argument.
