# Penultimate residue at the exact critical rank

Write b=(m+2)n+m. The rank criterion m(m+4)<2b+m+4
forces m≤2n or m=2n+1. Both use the multi-owner fan with
d=2 pure buckets, s=floor(m/2) pairs and u=m mod 2 singleton
transfers in each. The old chart only needed colours to be distinct
among the owners, not between an owner and a different physical sender.

When m≤2n, put the first owner in the old cyclic reserve of each pure
bucket. Colour the tail by the predecessor map and the marks by its
inverse. All other owners of a pure bucket j∈{0,1} use the tail
positions j+2t (1≤t<s); if u=1 send from position j in the same colour
as the old reserve. These are disjoint actual rows. This proves
second_top_room without the n≥2m requirement.

For m=2n+1, there are only 2n ordinary positions. Give the tail
an enumeration by all m colours. Its last position is a spare, used
as donor for the single lost colour whenever needed: lost colours
are distinct for the n cyclic shifts of a fixed dependent bucket.
Assign this spare its ordinary mark in the first ordinary bucket,
where no replacement is needed. For every ordinary-mark bucket,
a permutation provides m−2 senders avoiding both its owner and the spare.

The two pure buckets are now 1 and 2. Bucket j+1 has owner colours
2t+j for 0≤t<n. The first comes from old position j; the shift i
needed to lose colour j would be m−1, outside the n old columns.
Others come from the tail and none is the last colour. Send the
singleton from the tail of colour j. The same negative-relation
pair tests, Cauchy clearance, common open chart and integer lift apply.
Thus there is **no quotient or parity condition** in the resulting
penultimate-residue theorem, only the original critical-rank test.
