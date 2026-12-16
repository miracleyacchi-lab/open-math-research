# Simpler occupied-bin rank argument for G49A §1.2

`Bin.distinct_rank` chooses distinct nonzero evaluation nodes and obtains
injectivity on the first N addresses for every N≤n*m, 0<e≤m. Choosing
Nth-prefix length min(n*m,k*e) supplies the needed lower rank in the bin
test. At the convenient specialization, roots of unity identify
individual addresses modulo the evaluation length; the monotonically
ordered bin argument prevents an undetected column dependency. The
nonzero polynomial test then allows one to choose distinct nodes. This
replaces the bin rank argument built from adjugates and degree cases.

It does **not** prove G49A §1.1, which must still realize the tests
from actual normalized tangent rows. Consequently it is not imported
by the current submission entry, and no unconditional divisible-band
extension is inferred from this lemma alone.
