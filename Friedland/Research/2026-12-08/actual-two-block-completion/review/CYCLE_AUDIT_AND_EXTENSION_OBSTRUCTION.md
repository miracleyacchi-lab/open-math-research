# Independent cycle audit and an obstruction to its direct extension

2026-12-08 JST. Mathematical audit of
`shared-factor-completion/allocation/PROOF.md`, Section 7. This note does
not claim the general Friedland conjecture or a complete literature audit.
No existing proof, ledger, or git state was modified.

## 1. The conditional cycle lemma is correct

Use the notation of that proof: dim K_i = dim W_i = n, maps
A_i:K_i->W_i and B_i:K_i->W_(i+1), each of rank q, with the joint map
(A_i,B_i) injective. Assume both direct sums (25).

Set U_i=im A_i intersect im B_(i-1). Because A_i(ker B_i) is contained
in im A_i and complements im B_(i-1), the two images span W_i. Thus
dim U_i=2q-n=e. Inside the 2q-dimensional space
im A_i direct-sum im B_i, the intersection

    im(A_i,B_i) intersect (U_i direct-sum U_(i+1))

has dimension at least n+2e-2q=e. Its first-coordinate projection is
injective because B_i(ker A_i) intersects im A_(i+1) trivially by the
second direct-sum condition at i+1. Its second-coordinate projection is
injective by the first direct-sum condition at i. Hence its dimension
equals e and it is the graph of an isomorphism U_i -> U_(i+1).

The full equations then reduce to one cyclic monodromy equation.
Multiplying one B_i by a nonzero scalar multiplies that monodromy by the
same scalar, and det(I - sign*lambda*monodromy) has constant term 1.
The finitely many bad nonzero scalars can therefore be avoided. Such a
change is an actual rescaling of one component of a mixed first factor;
the radial first arm is unchanged. K_i and the image/kernel subspaces
in (25) are unchanged. This proves exactly the stated conditional lemma.

The promotion ranks in (24) also follow correctly from the exact pair
formula at own counts b, b+1, b+2, and the required nonzero minors can
coexist in the same actual-factor parameter space. They do not by
themselves prove (25).

## 2. What the two-block condition really asks

There are two first-axis planes U,V. Give U b pure full labels, V b+1
pure full labels, and use one shared mixed label with first factor in
U direct-sum V. Count all r actual radial pairs in both planes. The
remaining labels contribute only these radial arms.

For the control family a=b even >=6, c=2b+2, r=b(b+1)/2, the baseline
conormal dimensions are 3b and b+1. The shared mixed long-arm target
has dimension L=b+c-2=3b. Its joint rank must be 3b, leaving a
conormal of dimension b+1. It is not injectivity on a 4b+1 dimensional
source. This agrees exactly with (25).

The b own C factors of the first pair, the b+1 own C factors of the
second pair, and the shared mixed C factor are generically a basis of C.
After this legitimate simultaneous normalization, the two mixed
C-gradient images have disjoint supports: b+1 coordinates for the first
pair and b coordinates for the second. If these C projections have
their maximal ranks, the remaining B-only images have dimensions b-2
and 1 in the common (b-1)-dimensional target. Complementarity then
reduces to a line not lying in a hyperplane. This is a precise reduction;
maximal projection ranks and noncontainment require an actual-factor
proof, not arbitrary generic quotient spaces. Such a proof has now been
supplied in `local-construction/PROOF.md`; its independent audit is in
`LOCAL_CONSTRUCTION_INDEPENDENT_AUDIT.md` beside this note.

## 3. A general C-gradient capacity obstruction

The preceding counts have a structural limitation that does not depend
on the number or distribution of additional radial labels.

**Proposition.** Let dim B=b, dim C=c>=b+2. In two first-axis planes
take b and b+1 own full labels respectively, all common radial arms,
and one shared mixed label (y_*,z_*). On the ordinary generic-factor
open, write I_1,I_2 for their two mixed long-arm evaluation images in

    W = (B/<y_*>)^* direct-sum (C/<z_*>)^*,
    dim W = b+c-2 = L.

Then

    dim(I_1+I_2) <= min(L, 2c-b-4).                 (A)

In particular, if c<2b+2, the complement condition I_1+I_2=W is
impossible, with rank shortage at least 2b+2-c.

**Proof.** For a two-dimensional first factor, t>=b own full labels
with independent marked C factors, spanning B factors, and distinct
first-factor slopes force every marked C column of a conormal to
vanish. Indeed the own B arm at column j leaves a first-covector line
w_j times a B covector l_j. The other own C arms give l_j(y_i)=0 for
i!=j because their slopes are distinct, and the own radial arm gives
l_j(y_j)=0. Spanning of the y_i forces l_j=0.

Let Z_1,Z_2 be the marked C spans, of dimensions b,b+1. The C component
of I_j is contained in ann(Z_j+<z_*>). These spaces have dimensions
c-b-1 and c-b-2, while both B components lie in ann(y_*), of dimension
b-1. Consequently

    dim(I_1+I_2) <= (b-1)+(c-b-1)+(c-b-2)=2c-b-4.

The target bound L supplies the other term in (A). This uses the actual
same mixed y_*,z_*, not independent labels. QED.

The same proof gives a useful more general necessary condition. If two
pair groups have own counts b<=t_1,t_2<=c-1, then

    dim(I_1+I_2) <= min(L, (b-1)+(c-t_1-1)+(c-t_2-1)).

Thus complementary evaluation images require c>=t_1+t_2+1; otherwise
the rank shortage is at least t_1+t_2+1-c. This bound must not be
applied to an undermarked group t_j<b: its own C columns need not vanish.

The argument gives a bound on the generic full two-block tangent matrix.
Larger minors of that original polynomial matrix therefore vanish
identically on the restricted parameter space. Exceptional factor
choices cannot furnish a higher original tangent rank. No claim about
image dimensions on jumping-kernel charts is needed.

## 4. An infinite family where promotion ranks hold but (25) fails

Take any even a>=6 and set

    b=2a-1,     c=3a,     r=a^2.

This is an ordered critical perfect format:

    D=a+b+c-2=6a-3,
    abc=a^2(6a-3)=rD,
    c <= (a-1)(b-1)=2(a-1)^2.

The balanced pair count is 2r/a=2a=b+1. With b pure points per pair
and k=a/2 mixed labels, a pair's baseline dimension is

    n=L=5a-3.

One promoted label leaves b+1=2a dimensions, so each incidence rank is
q=n-(b+1)=3a-3. Two promoted labels leave

    [b-c+6]_+ = [5-a]_+ = 0.

Thus the exact analogues of the individual ranks and joint injectivity
in (24) DO hold on the actual common-factor open. Nevertheless

    2b+2-c = a,

so (A) forces the adjacent image sum to miss at least a dimensions of W.
The analogues of (25) are impossible for this entire infinite family.
The joint evaluation on a baseline pair plus an already-promoted pair
has kernel dimension at least (b+1)+a=3a instead of the target b+1=2a.

This is an actual-factor obstruction to deducing (25) merely from
promotion ranks. It is not a counterexample to the Friedland conjecture,
and no claim of unknown generic rank is made for these formats.

More generally, a perfect even-a format with balanced pair count b+1
satisfies

    c=(b+1)(a+b-2)/(b-1) <= 2b+2,

with equality if and only if a=b. Therefore this particular b,b+1 cycle
condition, without changing its support pattern, cannot extend from the
control family to any ordered member of this perfect-count family with
a<b. Counts, incidence supports, or the split axis must change.

## 5. What the retained local theorems do and do not supply

The following sources were inspected for this precise interpolation
problem; this is not a claim to have checked the entire archive.

- `2026-12-07/exact-pair-rectangular/PROOF.md` and
  `2026-12-06/two-slice-mixed-exact/PROOF.md` give the individual pair
  ranks and the simultaneous-open argument. Neither supplies the
  neighboring shared-label complement.
- `2026-12-08/quadruple-satellite-merging/PROOF.md` proves an exact
  generic four-slice formula only for 4<=t<=2b-4. The present two-block
  system has t=2b+2 full labels and therefore is outside that range.
  Also its b,b+1 purity restriction is stronger than unrestricted
  four-dimensional first factors.
- `2026-12-08/proportional-group-scaling/PROOF.md` gives the even-d
  expected formula at t=(d/2)n with n<=b. Here d=4 and t=2b+2 would
  require n=b+1, outside its hypothesis. Its remainder statement also
  keeps each relevant local count <=b.
- `2026-12-08/unrestricted-core-deformation-linear-tail/mixed/ACTUAL_MIXED_RELATIVE_POSITION.md`
  gives an exact exterior-coefficient/pencil criterion for actual mixed
  maps. It explicitly leaves general joint injectivity open. It is a
  diagnostic criterion, not the required nonzero two-block minor.

The control-family two-block minor, now proved in the separate local
construction, certifies sharpness of k=a/2 for that fixed-axis support
class and produces a reusable local construction. The abstract cycle
lemma itself works whenever its rank and complement hypotheses hold.
Neither result alone proves arbitrary
even formats, odd first dimensions, arbitrary rectangles, or the full
generic-rank conjecture. Sections 3-4 explain a concrete obstruction to
the most immediate proposed extension.
