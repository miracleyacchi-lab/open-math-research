# A full-map support-capacity obstruction

2026-12-08 JST. This strengthens the neighboring-image obstruction to
the entire original tangent map in a fixed support model. It is a
proved limitation of that model, not a tensor-rank counterexample.

## 1. The fixed model and its exact baseline

Work over C. Split A into s two-dimensional blocks A_i, let dim B=b,
dim C=c, and put L=b+c-2. There are t_i pure labels in block i and
k mixed labels, with total r=sum_i t_i+k. Fix, for every mixed label j,
an allowed set S_j of blocks; its first vector belongs to the sum of
those blocks. All its components in that sum are actual free parameters.

Assume

    b <= t_i <= c-1                                  (1)

for every block. Count the first arms of all r actual labels and the
two long arms of the pure labels. Let K_i be block i's partial
conormal. On the common generic-factor open, let

    kappa_i=dim K_i,       delta=sum_i kappa_i.

The retained exact pair formula gives each kappa_i=F_2(t_i;r); its
simultaneous-minor argument gives the same delta for this actual
common-factor baseline. The theorem below only needs these generic
baseline dimensions; it does not replace them by expected counts.

Define, for each mixed label,

    h_j = [c-1 - sum_(i in S_j)(c-t_i-1)]_+.          (2)

**Theorem.** Every original full tangent matrix in this fixed support
model has corank at least

    max(0, delta-kL+sum_j h_j).                       (3)

The statement includes special factor choices, even if their own-factor
spans or intermediate kernels jump. In (3), delta is the generic
baseline value for the fixed model, not the value of a jumping kernel.

## 2. Proof on the actual generic open

Let Z_i be the span of the t_i own C factors of block i. These factors
are independent on a nonempty open. The own B factors span B because
t_i>=b, and the own first directions in the plane A_i can be taken
pairwise distinct.

Under these conditions every tensor in K_i vanishes on Z_i as a
C-indexed matrix. At a marked C column the own B arm first leaves a
first-covector line times a B covector. The other own C arms annihilate
that covector on all other own B factors, and the own first arm supplies
the remaining marked factor. Spanning of B forces the column to zero.
This is the same actual-column argument as in the exact pair theorem.

At mixed label j=(x_j,y_j,z_j), write x_j=sum_(i in S_j) x_(ji).
The C-gradient contributed by block i is

    v -> H_i(x_(ji),y_j,v).

It vanishes on Z_i by the preceding paragraph and on z_j by that same
label's already counted first arm. Consequently its image lies in
ann(Z_i+<z_j>), of dimension c-t_i-1 on the generic open. Therefore
the total C-gradient at label j has image dimension at most

    min(c-1, sum_(i in S_j)(c-t_i-1)).

The B-gradient lies in ann(y_j), of dimension b-1. Both gradients use
the original shared y_j,z_j. In the target

    W_j=ann(y_j) direct-sum ann(z_j),   dim W_j=L,

the full evaluation map M_j from direct_sum_i K_i thus has rank at
most L-h_j. For the entire mixed map M=(M_j)_j,

    rank M <= sum_j rank M_j <= kL-sum_j h_j.

The full conormal is ker M, and its baseline domain has dimension delta.
Hence dim ker M >= delta-kL+sum_j h_j, proving (3) on the generic open.

All stated nonzero-factor, spanning, distinct-slope, own-C independence,
and z_j not-in-Z_i conditions are finitely many nonempty opens in the
same irreducible product of actual factor spaces with the specified
first-coordinate supports. They coexist with the baseline maximal-rank
conditions. The original full tangent matrix has polynomial entries on
this entire fixed-support space. A rank upper bound on its dense open
forces every larger minor to vanish identically. It therefore holds at
every specialization, including points outside that generic open. This
proves the theorem without extending a quotient-kernel assertion to a
jumping-kernel point. QED.

## 3. Tight budgets force a minimum support at every mixed label

Suppose the pure counts are uniform, t_i=t, and the exact baseline
satisfies delta=kL. If k>0, full rank requires h_j=0 separately for
every j. When t<=c-2 this gives the necessary condition

    |S_j| >= ceil((c-1)/(c-t-1))    for every j.      (4)

If t=c-1, the denominator is zero: all C-gradients vanish and every
h_j=c-1. Under the same tight-budget hypothesis, full rank is impossible.
The division in (4) must not be used at that endpoint.

Condition (4) is only necessary. It does not assert that the images from
the allowed blocks attain the sum of their dimensions, or that the
different mixed labels are jointly independent.

### A simultaneous B-gradient refinement

There is an additional capacity bound on the other component. Write
n_i=[2b-t_i]_+. The own C-arm row space R_i has dimension n_i
generically. The shared radial constraint puts H_i(z_j) in
ker(ev_(y_j):R_i->A_i^*), whose dimension is [n_i-2]_+. To verify
this, project the t_i own rank-one vectors to A_i tensor (B/<y_j>).
Their generic span has dimension min(t_i,2b-2), witnessed by coordinate
rank-one vectors. Adjoining A_i tensor y_j therefore gives annihilator
dimension [2b-t_i-2]_+=[n_i-2]_+.

Contracting this kernel with the actual first component x_(ji) cannot
increase its dimension. Consequently, with

    h^B_j=[b-1-sum_(i in S_j)[n_i-2]_+]_+,

the stronger full-map bound is

    corank >= [delta-kL+sum_j(h_j+h^B_j)]_+.        (4b)

The B and C shortages add because the target is their direct sum;
rank of an image is at most the sum of its two projected ranks.
The same polynomial-minor argument extends (4b) to every point of
the fixed support model. No claim of attaining these upper ranks is
made. In the sister family below the C shortage is the decisive one;
the B refinement does not change (5).

## 4. An entire pair-cycle fails on an infinite perfect family

For any even a>=4 take

    b=2a-1,    c=3a,    r=a^2,    s=k=a/2,

and put exactly t_i=b pure labels in every pair block. Then

    D=a+b+c-2=6a-3,    abc=rD,
    c<=(a-1)(b-1)=2(a-1)^2,
    L=5a-3,    H=bc-r=aL.

The pure count is sb=r-k, and the exact pair formula at t=b gives

    kappa_i=2H-bL=L,      delta=sL=kL.

For a mixed label with d_j allowed blocks,

    h_j=[3a-1-a*d_j]_+.

If every mixed label is supported in at most two blocks, then

    full original corank >= k(a-1)=a(a-1)/2.        (5)

This is a bound on the entire original tangent matrix for every point
in that support model. It does not merely show that sufficient
conditions (25) fail. In particular every pair-cycle, with any choices
of its actual factors or component scalars, fails at this balanced
minimal mixed count.

More strongly, if even one label has support at most two, its h_j is
positive; the tight total budget then makes full rank impossible.
Every mixed label in a full witness with these pure counts and k=s
must therefore involve at least three pair blocks. For a=4 there are
only two blocks, so no choice of the two mixed first vectors can make
this particular balanced model full. For a>=6, three-block support
passes this necessary capacity test but is not proved sufficient here.

## 5. The two natural perfect-count families exhaust this arithmetic case

Suppose a<=b, a is even, the original format is perfect, and its
balanced pair count is exactly b+1:

    2r/a=b+1,     r(a+b+c-2)=abc.

Eliminating r gives

    c=(b+1)(a+b-2)/(b-1)
     =a+b+2(a-1)/(b-1).

Because c is integral, b-1 divides 2(a-1). Since b>=a, the positive
integer 2(a-1)/(b-1) is at most two, hence is either one or two.
There are exactly two possibilities:

1. b=a, c=2a+2, r=a(a+1)/2. In the ordered critical range with even a,
   this requires a>=6. The actual two-block construction and the cycle
   lemma prove sharp k_min=a/2 for the specified smallest-axis model.
2. b=2a-1, c=3a, r=a^2. This is critical for even a>=4. The full-map
   bound (5) rules out every support-degree-at-most-two witness at the
   same balanced pure counts and k=a/2. Each mixed label needs at least
   three blocks.

Thus the positive and negative sister families exhaust this particular
perfect-count arithmetic case. This is not a classification of arbitrary
perfect formats or arbitrary point allocations. Other balanced counts,
unequal pure counts, more mixed labels, higher-dimensional blocks,
different first supports, and permutations of the split axis remain
outside the obstruction as stated.

## Dependencies and verification scope

The proof uses the actual pair conormal theorem in
`2026-12-07/exact-pair-rectangular/PROOF.md`, the baseline decomposition
in `shared-factor-completion/allocation/PROOF.md`, and elementary rank
and polynomial-minor arguments. No numerical extrapolation, unrelated
generic quotient spaces, or geometric formalization is assumed.

The earlier note `CYCLE_AUDIT_AND_EXTENSION_OBSTRUCTION.md` concerns
neighboring image sums. The present theorem is stronger because it
retains all mixed labels and bounds their entire original completion
map at once. Neither note asserts a generic tensor-rank defect.
