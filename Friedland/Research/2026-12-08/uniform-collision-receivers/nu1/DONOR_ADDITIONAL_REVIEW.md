# Additional independent review of actual donor-to-receiver collisions

2026-12-08 JST. Reviewer: the nu1 agent, independent of the donor-paper
author. **PASS for the statements and quantifiers in the reviewed
versions.** This is a paper review, not geometric Lean verification.

| Reviewed source in `../matrix/` | SHA256 |
|---|---|
| `REPEATED_PAIR_DONORS.md` | `2d9e06f3d04fb7999e6c1d5a614fc9262010d8bfd1149b14ddedd17c265db1f5` |
| `TAGGED_TRIPLE_RECEIVER.md` | `cee5bfa466dd37ca8bd4be7ed472a5958cf56f0800947d42af642929d0d5fbe2` |
| `DONOR_COLLISION_TRANSFER.md` | `84ec7489573ba31b1d49411d24a8b9cac41db4f381966e47b055e8776b0625d5` |

## Repeated donors and all their relations

The donor coordinate normalization is valid on the open of independent
own long lists. Pairing the original own arms with each matrix cell gives
exactly the displayed conormal: two coordinates on core-core cells, one
on each strip cell, and one on each off-diagonal same-slope head cell.
Different-slope head cells vanish. The dimension is therefore 2mh+b.

Both cyclic pairing constructions are valid. A contiguous block of
length at most n_max contains no pair of positions at circular distance
n_max when 2n_max<=t. Thus the strip permutation always pairs distinct
annihilator covectors and covers every strip coordinate once. Likewise
opposite halves of the b-cell color list have different colors when
every color has size at most b/2. The other corners of each rank-one
head probe vanish from the original own equations. Each stage therefore
gains two independently, for every prefix, not just at saturation.

The general transfer proof does not require a chosen basis of all donor
row relations. It appends explicit divided cross differences to the
original tangent rows. For nonzero deformation parameter each appended
row is already in the original row span. Nevertheless the all-G example
can also be checked at the level of the entire relation space. Impose the
additional nonempty open that the r radial products are independent.
After quotienting all radial arms, the donor target has dimension
2(m^2-r), while its own nonradial long-arm count is t0(2m-2). For
m=3(G+1), r=m^2/3 and t0=2G+3 their difference is exactly 2G.
Donor saturation then makes the donor relation space exactly 2G-dimensional.

The two ordered cross relations of each disjoint pair are independent
in the long-arm row domain. Normalize the independent donor own long
lists to coordinate vectors and use the corresponding complements to
the point's own long directions. Each ordered cross relation involves
two row coordinates not used in any other such relation. Hence all 2G
explicit relations are independent and form the entire relation space
at this additional common open. The argument includes G=1, where the
separate donor certificate supplies saturation. No missing arbitrary
relations are silently discarded.

## Tagged receivers and their actual factors

For m=3n+6 the ordinary/anchor block counts give m+1 own points and
exactly 3n^2+9n+5 external arms. The diagonal and ordered cross coranks
6,9,15,17 agree with the inherited finite-type theorem. Five probes leave
two dimensions on the six-dimensional anchor. The tagged cross rows
use the same two external long pairs and one common u, so the finite
106-to-108 certificate has exactly the required interpretation.

I inspected the literal row construction and its saved integer factors.
The separate independent recomputation in
`../literature/check_donor_certificates.py` verifies the tagged anchor
and the one-pair 2-by-6-by-6 donor at both primes. The donor base is a
certificate for the imposed collision family, rather than an appeal
to the unrestricted rank of its ambient format.

The reviewed receiver version also includes several tagged pairs.
With v six-dimensional anchors and (m-6v)/3 ordinary blocks, the own
count is m+v. Ordered anchor-anchor corank is 108-84=24; the new fixed
actual template fills it with eight successive rank-three probes.
I checked that `anchor_cross` constructs precisely the two original
ordered cross-arm families. The saved prefixes at both primes are
84,87,...,108, and the other independent reviewer recalculated them
with a separate implementation. Each anchor retains two dimensions
and has its own tagged pair and u. Thus all 2v cross rows act on
disjoint anchor diagonal remainders.

The count E0=(3m^2-(m+v)(2m+1)-2v)/3 is an integer and is at least
2v under m>=6v. All earlier sector coranks are divisible by three.
Adding further external arms only shrinks the already detected
conormal, so the extra-arm statement does not assume a particular
smaller generic conormal dimension.

## Simultaneous opens and actual deformation

The common parameter space retains all long pairs freely. Donor slope
equalities constrain only donor first factors. They impose no constraint
on a receiver's external long pairs, including its tags. Conversely,
receiver first factors do not occur in the donor's external first-arm
equations. Each required local minor therefore pulls back to a nonzero
polynomial on one shared irreducible parameter space. Different local
witness specializations establish nonemptiness of the different opens;
their product gives a single common tuple. No simultaneous prescribed
conormal subspaces are asserted.

At the initial first-factor splitting, retaining all radial arms makes
the full conormal the direct sum of the local kernels. The donor kernel
is zero. A cross jet assigned to A_g has first support only in A_g,
so its restriction to the other receiver kernels is zero. This gives
a block diagonal injective receiver map. Disjoint donor pairs can all
be deformed with one scalar parameter. The appended polynomial matrix
has full rank at zero, hence also for some nonzero parameter where all
its rows belong to the original tangent span.

The resulting all-G family uses exactly t0+G(m+1)=m^2/3 points.
Its generic-rank coverage was already known; the new content is the
specified actual deformation and reusable donor/receiver statements.
It is not a proof for the earlier one-common-mixed-point arc or for
arbitrary new critical formats without checking the local hypotheses.
