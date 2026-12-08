# Ordered allocation with a unique global determinant coefficient

2026-12-08 JST. This note proves an integer packing lemma and its actual
block-detector assembly consequence. The packing argument was proposed
by the root researcher and checked independently by the relation-incidence
agent. It explicitly resolves the cancellation issue left by an arbitrary
feasible allocation. No geometric Lean verification is claimed.

## 1. Exact combinatorial statement

There are ell nonempty rows of cells. The labels within each row are
distinct, totally ordered, and every row contains the same least label n0.
There are N cells in total. We will remove cells from each row in decreasing
label order, so each block receives a consecutive chunk of that row after
all chunks assigned to earlier blocks.

There are d positive-deficit blocks of capacities `c_1,...,c_d`, each
at least two, and any number of ordinary blocks of arbitrary positive
capacities. Their total capacity is N. Assume

    ell <= N-d.                                                   (1)

**Ordered packing lemma.** Order the positive-deficit blocks by
nondecreasing capacity and put all ordinary blocks last. There is an
allocation filling every block such that:

1. Each row is allocated in decreasing-label order through the ordered
   block list; a block's share is a consecutive chunk, possibly empty.
2. Every positive-deficit block contains at least two different labels.

No nesting assumption between rows is required. In particular the lemma
applies to first-index rows of a reserved lower ideal: each contains its
base long cell B0C0, which has the common least monomial exponent.

### Proof by induction on the remaining positive blocks

At a stage let N and ell denote the remaining cells and nonempty rows,
and let d>=1 be the remaining positive block count. The invariant is
(1). Let c be the next capacity and put N'=N-c. Since subsequent positive
capacities are at least c,

    N' >= c(d-1).                                                 (2)

Set

    t=max(0, ell-(N'-d+1)).                                       (3)

Then t<=c-1: this follows from ell<=N-d=N'+c-d. Also t<=ell, because
N'-d+1>=0 by (2).

If t>0, first remove all cells in t shortest remaining rows. Their total
length is at most tN/ell. Since ell=N'-d+1+t, the inequality tN/ell<=c
is equivalent to

    (c-t)N' >= c(d-1),                                            (4)

which follows from t<=c-1 and (2). Thus these complete rows fit in the
block. If any has at least two cells, the block already has two labels.
If all are singleton rows, they all have label n0 and use only t<c
places. A remaining nonsingleton row exists because N-ell>=d>0 and
removing singleton rows does not decrease that excess. Remove its first
cell, whose label is greater than n0. The block is now mixed. Fill any
unfilled places by arbitrary further legal prefix removals.

If t=0, a nonsingleton row again exists. Remove its first two cells;
they have different labels and fit since c>=2. Fill any remaining places
by arbitrary legal prefix removals.

In both cases the block is full and mixed. At least t complete rows
were removed when t>0; when t=0 the old ell already satisfies the next
bound. Thus the new number ell' of nonempty rows satisfies

    ell' <= N'-(d-1).                                             (5)

Each nonempty row still contains its old least cell n0, because only
decreasing prefixes were removed. The induction hypotheses persist.
After the last positive block, fill the ordinary blocks by arbitrary
legal prefix removal. This proves the lemma. QED.

The proof includes the case N'=0 at the final block: t=ell, all remaining
rows fit, and (1) ensures that at least one is nonsingleton. It also
includes d=0 from the start, when no mixed-block condition is imposed.

## 2. The exact linear-algebra interface

For each block g let its residual space V_g have dimension c_g and let
its available first reserve be W_g. Its actual scalar response to a cell
of exponent n and first vector alpha is a linear map

    M_(g,n):W_g -> V_g.

Assume the following LOCAL statements, with the same actual long-factor
family and the same permitted exponent range:

* On an ordinary block, every c_g distinct `(i,n)` cells can be made
  independent by selecting one vector alpha_i,g in W_g per first index.
* On a positive-deficit block, every such pattern that is not entirely
  one exponent can be made independent. Its reserve dimension is c_g-1.
* An ordinary reserve dimension is at least c_g.
* Multiplying the actual pure nodes in block g by a nonzero scale R_g
  preserves its homogeneous quotient subspace and its reserve, and
  multiplies its exponent-n input by R_g^n.

In the intended application the ordinary 9-slice block has (c,dim W)=(5,5),
the positive 11-slice block has (7,6), and the coupled positive 10-slice
block has (6,5). The 9-slice local theorem is inherited, and the complete
11-slice local theorem is in `ELEVEN_LOCAL_COLUMN_THEOREM.md`. Applying
this assembly to a 10-slice block requires its full simultaneous-column
theorem, not just a single-column rank check. Other ordinary blocks may
be used if their full local theorem has been established.

Suppose the target cells have N=sum c_g and ell first rows, with the
common least exponent, and

    ell <= sum dim W_g.

For the intended blocks this is exactly ell<=N-d. When ordinary reserve
dimensions are larger, use the explicitly stated combinatorial condition
ell<=N-d as well; extra reserve alone is not silently substituted in (1).

**Assembly theorem.** Under these hypotheses there is one actual choice
of block first covectors and positive node scales making the full N-column
residual map invertible. The ell resulting first covectors can be
independent in the whole reserve direct_sum W_g.

## 3. Why the ordered allocation prevents determinant cancellation

Take the ordered allocation from Section 1. Let k_ig be the number of
cells of first row i assigned to block g. Introduce independent scalar
variables z_ig and replace the block component alpha_i,g by
`z_ig alpha_i,g`. These are permitted choices of the actual first
covectors. Also scale the actual block nodes by R_g as in the interface.
The block-g column for `(i,n)` is now

    z_ig R_g^n M_(g,n)(alpha_i,g).                               (6)

A fixed nonzero scalar attached to a long projection cell by the actual
radial formula can be factored out of that full column in advance; it
does not affect the proof.

Expand the square N-by-N determinant by its block row groups. An ordered
partition of the source columns contributes a signed product of its
local c_g-square determinants. Its degree in z_ig is exactly the number
of row-i cells assigned to block g. Therefore the coefficient of

    product_(i,g) z_ig^(k_ig)                                    (7)

receives contributions only from partitions with the specified row/block
counts. Those counts already enforce each block's capacity.

Within this coefficient, order the R_g lexicographically in the block
order. To maximize the exponent of R_1, each row i must supply its k_i1
largest labels. This choice is unique, because labels inside a row are
distinct and the per-row count is fixed. No loss in one row can be offset
by a gain in another: each row has its own independent maximum. Having
fixed block 1, the same argument uniquely selects the largest remaining
k_i2 labels from each row for block 2, and so on.

The unique lexicographic leading partition is therefore precisely the
ordered-prefix allocation from Section 1. Its coefficient is, up to sign,

    product_g det[M_(g,n)(alpha_i,g)]_(cells allocated to g).      (8)

Each local factor is a nonzero polynomial by its actual local theorem:
ordinary blocks have no extra restriction, and every positive block is
mixed by construction. The vector variables for different blocks are
independent. Their product is nonzero. Hence the coefficient (7), and
then the full determinant, is nonzero.

This is stronger than showing that some feasible allocation has nonzero
local minors. The z_ig multidegrees first isolate the row/block counts,
and the R_g leading order then isolates exactly one column partition.
No sum of competing local products is assumed not to cancel.

## 4. First-covector independence and actual factor compatibility

The nonzero determinant condition is a nonempty open in the irreducible
parameter space of alpha_i,g, z_ig and nonzero R_g. Independence of the
ell combined first covectors is another nonempty open, since
`ell<=sum dim W_g`. At z_ig=1 the vector components are arbitrary in that
direct sum, demonstrating nonemptiness of this second condition.
Thus the two opens intersect.

In the actual geometric receiver families the equations and exhibited
minors have real rational coefficients. A nonzero real polynomial cannot
vanish on a positive open box. Positive node scales and the finitely many
inequalities making all global nodes distinct can therefore also be
imposed. Distinct positive nodes automatically have distinct squares.
Scaling leaves the homogeneous quotient subspaces unchanged as required;
no output matrix is chosen independently of its actual factors.

For a small-projection reserved lower ideal, the standard Ferrers
assignment makes the actual radial response a nonzero scalar times
`D^n alpha_i` in the no-overflow range. It uses the same global tail
powers and mixed long lines in every block. The present construction
therefore gives a single actual head. First-coordinate transport and the
effective row-span stabilizer can be applied only after checking that
the assembled mixed tuple has the required spans/flag and exact point
count, as in the accompanying actual block proofs.

## 5. Scope, checks and use in the continuation

The ordered packing lemma and determinant theorem are proved for all
finite row lengths and all block counts satisfying their hypotheses.
`verify_ordered_allocation.py` checks the constructive invariant on
exhaustive small partitions and larger examples, and independently
checks leading-partition uniqueness in small enumerated assignments.
Those finite controls are not the reason the general lemma holds.

This note supplies the global step for a chosen collection of proved
local receivers. It neither supplies a missing local theorem nor changes
the exponent, core-correction or mixed-tuple hypotheses of those receivers.
In particular a thin arithmetic band requiring a different coupled
ordinary block must first provide that block's actual local theorem.
