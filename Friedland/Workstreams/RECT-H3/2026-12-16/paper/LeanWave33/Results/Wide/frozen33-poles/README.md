# Sparse quotient model

Build with Lean 4.33.1 in order WideSchedule33, WideFull33, WideDetect33,
WideDecode33, WideEdge33. The first two are independent. Logs are successful
per-module excerpts through the checked marker, using -j1 and warnings as
errors. Replay each olean by leanchecker -v <module> in the same project.

For arbitrary b>0, m≥0, (b+m)c≤by, normalize two Vandermonde tables V
and W on b+m nodes. V has m+1 coordinates and its prescribed basis rows
are the initial ordinary node and all m poles. W has b coordinates and its
prescribed basis rows are the b ordinary nodes. These are explicit square
matrix inversions, not a genericity premise.

The b diagonal and m(b−1) edge equations are derived from rank-one Z
arms (tags_derive). Their common annihilator on the first m+1 rows has
coordinates ∑ᵤ f(u,k)V(u,i)W(u,j) (extracted); the last row is fixed by
the diagonals. At each of y genuine Y labels, a separating vector kills
exactly m hidden nodes. The b remaining W rows form a basis. Each node
is visible on at least c distinct labels by the cyclic schedule, so
Vandermonde interpolation annihilates all coefficients (detect).
The attachment to the actual tangent map is a separate composition
module, WideSparse33. No full PaperInputs field is asserted here.
