# Positive excess: primal matched-order receiver chart

This note records the remaining coordinate-specialization proof. The Lean
matrix `primalMatrix` has a full receiver block and K off-matching blocks;
it does not choose an arbitrary Gale space or independent edge columns.
The outer perturbation replaces the matched edge weight by δ. Any
off-matching output can be realized in the δ-limit from the ordinary donor
chart with unmatched rows only. A matched output from coefficient data
annihilated on all unmatched targets is realized *exactly*, for every
nonzero δ, by dividing its weighted lift by δ. Thus after common
nonvanishing of the chart rank tests, two actual nonzero specializations
give the bounded grid.

## Proposed coordinate witness for the combined receiver test

Use t=K, d=s−1, n=q−1 and e=q·d−(t−1), with 0<e<d. A single receiver
j and its matched donor i are fixed. The other n receivers of donor i are
h=1,...,n, all different from j and i. Split the middle axis as
`L = W ⊕ (⊕_h D_h) ⊕ M ⊕ E ⊕ J`, with dimensions
`1,d,...,d,d−e,e,d+1−e`, respectively. Let w span W. Give i the
basis consisting of w and w plus each coordinate vector in
`(⊕ D_h)⊕M`. Give j the plane `Y_j=(⊕ D_h)⊕J`. For h use
`Y_h=(⊕_{k≠h} D_k)⊕M⊕E⊕J'`, where J' is J with a fixed coordinate
vector v replaced by v+w. (Arbitrary other outside groups use any t-plane
surjecting onto L/Y_j.) The dimensions are all t. Since v∈Y_j, the
subspace Y_h projects onto L/Y_j: it supplies W from v+w, M, and E.
Moreover, its intersection with the donor plane is exactly
`(⊕_{k≠h}D_k)⊕M`. In particular the radial `y_{iu}`, which has
w-coordinate 1, lies outside Y_h and Y_j.

For each marked donor slot u, the arbitrary right-hand side rows at all
n unmatched targets are independently covered: modulo `Y_h+ℂy_{iu}`,
the donor vectors map to coordinate projections onto D_h. This follows
by subtracting the w-coordinate times y_{iu} before taking those
projections. Prescribing the lower rows arbitrarily can therefore be
done first; the remaining difference has zero lower rows. Among that
kernel, the matched middle-space values contributed by the donor,
the private matched owner and radial inputs, cover exactly all
coordinates other than E: the common-domain component from M is
invisible on every off-matching quotient and its image in the matched
quotient is independent, while the remaining axes are supplied by
Y_j and y_{iu}. The same complement E works for every u.

In the right axis put the receiver and all q incident donor groups
in (q+1) disjoint coordinate blocks of size t; this uses no disjointness
for nonincident groups. In the full receiver chart, owner columns cover
any column on the receiver block and every Y_j direction; uniformly
available unmatched donor columns cover their own blocks. The matched
kernel rows cover the matched block modulo E exactly as above. Hence the
only remaining targets are the exterior right coordinates with left
space L/Y_j, and the E targets for each of the t coordinates in the
matched donor block.

The outside label count is at least
`s*(C-(q+1)*t)+t*e`. Each outside label's middle factor can project
surjectively both to L/Y_j and to E, including when its owner group's
plane was fixed to one of the Y_h above. Assign disjoint outside labels
to the remaining positions; using right coordinate axes makes each
selected outer product a corresponding coordinate unit vector. This
rank condition is a nonempty polynomial open in the independent basis
coordinates of all outside labels and their right factors (the fixed
planes Y_h are not being varied). The additional constraints that all
variable lists form bases of their prescribed planes are also
nonempty polynomial opens in the same space. Intersect them, so no
nonbasis specialization is used in the quotient reasoning. At this point
the receiver chart is full rank in actual shared raw labels. For another
receiver we redo the specialization solely to prove that chart has a
nonzero minor, then take the common nonvanishing across all receivers;
the coordinate prescriptions are not imposed on multiple receivers at
once.

Lean status: the outside projected-coordinate witness is checked in
`MatchingOutsideWitness.lean`. The full application of this construction
to `primalMatrix` is not checked; it must still formalize the tilted
spaces, the kernel/image characterization, the quantified basis-open
intersection, and the identification of the projected remaining rows.
