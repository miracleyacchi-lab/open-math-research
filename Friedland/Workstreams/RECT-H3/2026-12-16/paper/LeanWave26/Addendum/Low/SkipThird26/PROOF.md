# A missing cyclic shift frees two representatives

Write b=(m+2)n+3. The key change is to rotate dependent row j in
column i by i mod (m−1), not i mod m. The preceding colour j−1
mod m is then never carried from this row. When the recipient requires
replacing a core donor of colour d, use ordinary row
m floor(i/(m−1))+d. The quotient and the shift recover i, so the
replacement map is injective. For q=floor(i/(m−1)) positive,
m(q+1)≤2((m−1)q+1)≤2n follows from (m−2)(q−1)≥0.
The q=0 branch uses m≤2n. No replacement lies outside the old rows.

Give the two ordinary buckets and bucket zero a tail label each, and
colour the tail as the next three ordinary indices 2n,2n+1,2n+2
reduced mod m. For the remaining pure bucket j≠0, d=j−1 mod m
is at most m−2. Give it the two distinct rows d (pair owner) and
m+d (singleton sender), interpreting the latter as a tail row if
needed. Both exist since m≤n+2 implies m+d≤2n+2. The missing
shift keeps both clear of the core. One and the same colouring and
marking works for every bucket. The actual row map is instantiated
by TailActual.slices, so no abstract local rank is presumed to
imply the global conclusion.

BlockThird26 checks the exact critical rank. BlockBand26 uses the
previous third gap for the small exception m=3 and combines the
result with old sharp offsets and the complete fifth gap. There is
no finite extrapolation. The newly won widths include every
m≥6, n=m−2,...,2m−1 in residue 3 as measured against the earlier
uniform residue-3 theorem. This comparison does not claim disjointness
from every other previously established region.
