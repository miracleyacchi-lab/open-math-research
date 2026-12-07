# Coordinate marks and the exact fork reduction at m=a squared

Independent structural reduction, 2026-12-08 JST. The full detector assertion
at the end is **not proved**. This note preserves the corrected stabilizer
argument and explicitly separates a bound on profile types from the false
bound on the number of marked leaves.

## 1. Parameters and normalized actual marks

Work over C. Let m=a^2, take the one-mode core h=(a-1)/2, and let
q=(m-h)/2. This core parity is admissible when a=3 modulo four. At the critical
rank r=ceil(a*m^2/(a+2m-2)), put k=r-a*q and gamma=4k-a. Exact arithmetic gives

| a | h | k | gamma | a-k | h-k |
|---|---:|---:|---:|---:|---:|
| 8u+3 | 4u+1 | 3u+1 | 4u+1 | 5u+2 | u |
| 8u+7 | 4u+3 | 3u+3 | 4u+5 | 5u+4 | u |

For u>=1, k<=h<a. Generic lists of k first, second, and third mixed factors
are each independent, so changes of basis normalize the common points to

    P_j = e_j tensor f_j tensor g_j,  1<=j<=k.           (1)

Call these k coordinates *marked*, and the remaining coordinates *unused*.
The unused dimensions are a-k in the first factor and u in each long factor.
The exact core conormal K is coordinate: it is spanned by tensor covectors
whose indices do not contain the same marked label in two different factors.
Indeed the core tangent of P_j consists exactly of cells having label j in
at least two factors. The coordinate tangent sets for different labels are
disjoint, hence

    dim K = Z = a*h^2-k(a+2h-2).                        (2)

The intrinsic head-block family allows arbitrary pure first bases and pure
head/tail parameters, as in `../sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`.
Its homogeneous-injectivity open is nonempty here: Section 3 of
`EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md` constructs a full homogeneous
star matrix whenever 5*gamma<=3a, which holds in both rows for u>=1; a generic
small perturbation makes each long list independent while retaining that
minor, and the resulting mixed lists can be transported to (1).

## 2. The exact stabilizer poset

In each factor, order the unused covectors as a chain and place every marked
covector above **all** unused covectors. Distinct marked covectors remain
incomparable. This is the fork poset relevant here.

The connected solvable subgroup consisting of the coordinate diagonal torus,
triangular actions on the unused coordinates, and shears that add arbitrary
unused covectors to a marked covector stabilizes the marked point lines and
all their tangent spaces. The intrinsic block family is equivariant under
this group. Equivalently, on primal vectors the shears fix each marked vector
and add marked components to unused vectors. Point-line rescalings merely
rescale mixed equations and do not affect their rank.

Consider the projective bad locus in Gr(gamma,K) on which every admissible
actual block has rank less than gamma. If it is nonempty, the same Borel
fixed-point argument as `../sources/PREVIOUS_BOREL_AND_FERRERS_PROOF.md`,
Section 1, gives a fixed gamma-plane. The full diagonal torus has distinct
tensor-coordinate weights, so this plane is coordinate. The shear and
triangular invariances say precisely that its coordinate set I is a lower
ideal of the product of the three fork posets, contained in the allowed
coordinate set of K. Replacing a marked coordinate by an unused one cannot
leave that allowed set, so no additional boundary qualification is needed.

This is a different fixed-point problem from an equal-codimension-gamma
reserve in all three factors. In particular the long unused dimensions are
only u, and its fixed planes can contain marked long-factor covectors.

## 3. Which cells can occur in a gamma-cell ideal?

For u>=1, the first unused dimension a-k is at least gamma in both rows of
the table. A cell with a marked first coordinate would force all a-k unused
first-coordinate replacements in addition to itself. Thus no such cell can
occur in a gamma-cell ideal.

A cell with marked coordinates in both long factors, if allowed at all,
forces at least (u+1)^2 cells: independently replace either marked coordinate
by any of its u unused predecessors. The equal-label marked corner is already
excluded by K; a permissible unequal-label corner has the full indicated
lower rectangle. Consequently two-marked-long cells are impossible when

    (u+1)^2 > gamma.                                  (3)

The exact thresholds are u>=3 for a=8u+3 (a>=27), and u>=4 for a=8u+7
(a>=39). The earlier u=2 equality in the first row does not exclude such
cells, and u=3 in the second row also does not exclude them.

Above these thresholds every cell lies either entirely in the unused
coordinates or has exactly one marked long coordinate. This eliminates
two-marked-long corrections but leaves genuine marked-coordinate tests.

## 4. Correct finite-profile statement; no bounded leaf count

For each marked second-factor label j, let J_j be the set of unused
first/third coordinate pairs occurring with that label. It is a lower ideal
in the product of those two unused chains. Let J_B be the union of all J_j.
Each element of J_B forces u distinct fully unused cells, obtained by
replacing its marked second coordinate by the u unused predecessors. Therefore

    |J_B| <= floor(gamma/u).                           (4)

The analogous union J_C of the marked third-coordinate profiles satisfies
the same bound. In the first row this bound is four for u>=2; in the second
it is four for u>=6 (and five for u=4,5). Thus for both large families there
are at most four coordinate positions in each union of marked-leaf profiles.
There are only finitely many possible profile shapes of that size.

**There is no constant bound on the number of marked leaves.** Different
marked leaves can share all unused predecessors. In the a=8u+3 row, fix the
minimum unused first and third coordinates and include every second-factor
coordinate. This is a lower ideal of h=gamma cells containing all k=3u+1
marked second leaves. In the a=8u+7 row the same face has h=gamma-2 cells;
append two successive unused first-axis cells over the minimum second/third
coordinates to obtain a gamma-cell lower ideal still containing all k leaves.

Accordingly (4) gives a finite list of profile **types**, with unbounded
multiplicities. Since the common mixed labels couple the two long factors,
one can keep track of the pair (second profile, third profile) for each
marked label and its multiplicity. No finite list of determinants independent
of u has been proved merely by this profile bound.

## 5. The exact remaining detector statement

For every permissible gamma-cell fork ideal I, one would need actual pure
head parameters with homogeneous strip matrix of rank a and augmented rank
a+gamma=4k on I. The mixed marks are the same normalized tuple (1); all four
mixed-head equations, including both core-tail corrections, must be used.
If this is proved for every I, the fixed-point argument gives a block of rank
min(gamma,dim S) on every residual subspace S of K. Independent blocks then
remove gamma*q dimensions, and

    gamma*q-Z = r(a+2m-2)-a*m^2 >= 0                  (5)

would prove the critical full span at m=a^2 in these two residue families.

This note does **not** prove those fork detectors. In particular, a marked
long covector need not annihilate a mixed factor, so the old star-only
reserved-tensor formula cannot be substituted without its correction terms.
A degeneration to collapsed star marks must track the dual marked covectors
and the common support as well. The all-marked-leaf examples in Section 4
show why one cannot always choose an unused marked label to carry a spare
star coordinate. The controlled proper-subset normalization and the
exceptional star-column identity are separately recorded in
`../interpolation/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md`.

The established result here is the precise reduction and its corrected
combinatorial bounds, not the full conjectural detector assertion.
