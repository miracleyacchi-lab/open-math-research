# Reproducible checks
Python 3 and numpy. In this directory:
```sh
python check.py
python local.py
python literal.py
sha256sum -c SHA256SUMS
```
check.py: exact bounded arithmetic comparison of A/C gates, middle-axis swap gates, and explicit family formulas; A=6,8,...,50, B=4..70, L<C<min((A-1)(B-1),400). Counts are oriented formats and may overlap other prior theorems. Mixed gates and axis swap tests are not disjoint; no finite extrapolation.
local.py: 693 local exact GF(1009) ranks of ordinary and true divided-difference rows, using a genuine target quotient computed from its own target rank-one radial products, including clipped and square cases. This is a local test, not the full tensor.
literal.py: checks radial dimension and exact quotient tangent rank of eight literal full original formats modulo 1009 with concrete factor arrays in literal.json.
All arbitrary-parameter statements rely on PROOF.md and pinned geometric dependencies, separately from tests. No Lean or external audit.
