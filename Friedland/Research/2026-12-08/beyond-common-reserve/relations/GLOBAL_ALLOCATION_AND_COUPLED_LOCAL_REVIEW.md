# Independent review of ordered allocation and the coupled local receivers

2026-12-08 JST. **PASS for the three paper results listed below.**
The reviewer independently read their complete proofs and recomputed
the key coupled-block identities. This is not a Lean verification or,
by itself, an audit of a later full universal theorem.

| Reviewed artifact | SHA-256 |
|---|---|
| `GLOBAL_ORDERED_ALLOCATION.md` | `03f74ce49aed98e5b80e0a015217ed03d1b47d58e6a6bdcd9e32950ea9cbd860` |
| `EIGHT_LOCAL_COLUMN_THEOREM.md` | `cbb310a2714ce9ccb3952f13c9aba3438a3460d8c57925e05d05bbf66af73a69` |
| `../controls/TEN_LOCAL_COLUMN_THEOREM.md` | `da6165f087eb7478104a4762f6256f511ddd3cb909bfe673d5eaa2b0984288b0` |

## 1. Ordered packing and its boundary cases

At a stage with N cells, ell nonempty rows and d deficit blocks,
`ell<=N-d` guarantees a nonsingleton row. For next capacity c, sorting
the deficit capacities gives `N'=N-c>=c(d-1)`. With
`t=max(0,ell-(N'-d+1))`, the inequalities t<=c-1 and t<=ell are valid.
For t>0, the t shortest rows have total length at most tN/ell<=c:
the latter inequality is exactly `(c-t)N'>=c(d-1)`.

If those rows are all singletons, their label is the common least n0;
a remaining nonsingleton supplies a strictly larger label in one more
place. If t=0, the first two cells of a nonsingleton row already give
two labels. Filling the rest by legal decreasing-prefix removals can
only remove further complete rows, so the next row-count invariant
holds. Every retained row still contains n0. At the final N'=0 case,
t=ell and the excess N-ell>=1 ensures that the completely removed rows
are not all singletons. No terminal exception is omitted.

## 2. The actual determinant does not rely on an arbitrary partition

The independent z_ig scalings are allowed scalar changes to the actual
block components of the first covectors. In the block Laplace
expansion their multidegree fixes each row/block count k_ig. Inside
that coefficient, lexicographic maximization of the node scales R_g
uniquely selects the largest remaining k_ig labels from every row.
Each row reaches an independent maximum; an alternative in one row
cannot be offset by another exceeding its own maximum.

Thus the leading partition is exactly the constructed ordered packing.
Its coefficient is a product of local nonzero determinant polynomials
in independent block variables. It cannot cancel against another
partition. This establishes the global nonzero polynomial with actual
shared monomial factors. It is strictly stronger than combinatorial
feasibility alone.

First-covector independence is a separate nonempty open in the same
irreducible parameter space. Positive scales and globally distinct
nodes can also be imposed. The review confirms that when ordinary
reserve dimensions exceed capacity, the artifact explicitly retains
the necessary condition ell<=N-d instead of silently inferring it
from a weaker reserve bound.

## 3. Eight- and ten-block actual row spans and inverse-power minors

Both blocks use H0 made from two chains and H1 obtained by adding the
link between their first coordinates. The extra E rows sum to the
star row and are independent modulo the paired rows. Their actual
point counts are respectively seven and nine.

For any nonzero integer r, writing x=2^r gives on each chain the
stated one-dimensional kernel of `[H0;H0D^r]`. Its first entry is one.
The link equations on the two chain kernels have determinant
`x^6-x`, which is nonzero for positive x!=1. Hence the actual E
systems are invertible at r=1,2 and force p1=q1=0. This justifies the
four-column radial images used in both proofs.

An independent symbolic construction gives for a five-chain, with
z=2^n,

    det(H5 D^(-n)[v5,D^3 w5])
      =62(z-8)(z-2)(z-1)(2z-1)/z^8.

Equivalently, at x=2^(-n) this is

    62 x^4(x-2)(x-1)(2x-1)(8x-1).

It is nonzero for n>=4. The arbitrary-power kernel and its four-row
minor `-x^4(x-1)^2` were also independently recomputed. On the
three-chain of the eight-block, direct subtraction gives the displayed
remaining determinant `T^(3-2n)x(17-31x)/2`, which is positive in the
stated range. Thus the eight-block M_n is an isomorphism on W, while
the ten-block M_n is injective with a hyperplane image.

Two explanatory transcription errors in the first eight-block draft
were identified and corrected before the reviewed hash: the first
column's exceptional integral exponents are n=0,-1, and the two
geometric bases have ratio 32. The n>=4 conclusion was unaffected.
The reviewed version contains the full exact determinant above.

## 4. Simultaneous columns for every required multiplicity pattern

All listed eight- and ten-block support vectors satisfy every row of
their common reserve matrix, including the link. The coordinate
quotient arguments use valid complementary minors. In particular the
five-chain minors on rows (2,5) and (1,5) independently evaluate to
-3052 and 2046. The functional `(38,31,17,0,0)` annihilates both
five-chain homogeneous columns; the three-chain version annihilates
its corresponding two columns.

The four-power obstruction is rigorous for all integer exponents:
a real four-term polynomial vanishing at 2,8,16, after dividing by
its least power, has derivative with no positive zero after 16.
Its absolute value is strictly increasing there. Therefore
`P(128)/P(64)>2^n_min>=16`, contradicting the required 38/31 ratio.
A complex dependence of the real matrix would imply a nonzero real
dependence, so no field issue arises. Coinciding exponents between
different first groups do not affect this quotient argument.

The remaining pair quotient is exactly `f(n)(-1,32^n)`, with
`f(n)=31*4^n-38*2^n>0` for n>=4. Distinct exponents therefore give
a nonzero two-column determinant. These calculations, the disjoint
support Vandermonde cases and ordinary singleton completion exhaust
the eight-block partitions.

For the ten-block, the transversality of G and GD^r implies that its
monomial hyperplanes are pairwise distinct. The repeated-span condition
of not lying in each singleton hyperplane is a nonempty open, which
intersects the independence open in the full irreducible source
parameter space. Each singleton then surjects to the remaining
quotient. This covers all eleven partitions of six. The only local
exception is correctly retained: six equal exponents lie in a
five-dimensional image. The corresponding exception is exactly what
the ordered mixed-block allocation avoids.

## 5. Arithmetic boundaries and scope

For epsilon=4 and d=gamma-delta equal to 0 or -1, the eight-block
assemblies have precisely the first dimension, surplus, reserve and
mark count stated in their table. At a>=257 their block counts are
nonnegative. They use only ordinary receivers, so the inherited
distinct-weight hierarchical scaling applies without an extra packing
restriction. Their actual H0 inside H1 flag matches the prescribed
mixed tangent space.

The three reviewed components therefore provide their stated local
and global assembly conclusions. A full universal theorem must still
list all gamma ranges and fixed-plane types, verify every needed
block decomposition and apply the proper bad-locus/open-core argument.
Those integration steps are not replaced by this component review.
