# Fixed projection when the middle variables move

When varying middle coordinates, the third-factor trick of projecting
modulo the allowed auxiliary evaluations does not by itself suffice:
the image being divided out also varies. Moreover the regular middle
points span a proper subspace in the paired stratum. Asking uniquely
for all ambient coefficients of every auxiliary functional would give
a false test.

Fix a linear idempotent π on the middle space. Assume only that π fixes
the middle points used for divided comparisons (OnPlane). For the H
test these are the regular points, not the partners; for G use the
identity on the whole middle space. Gauge each free functional L by
L∘π = L. Every allowed solution can be replaced by L∘π, as the tested
points are fixed by π.

For direct linear test A on sheet pairs, use a single linear map on
(sheet pair, family of functionals) returning A applied to the sheets,
the divided comparisons minus the functional evaluations, and the
gauge defects L∘π−L. Only distinct slopes or the genuine diagonal are
used. The gauged full test being injective implies that the original
directional test has zero sheet kernel. In the reverse direction one
needs uniqueness of the gauged evaluations (Essential), which is
proved for the paired H-test if the gauged duals are determined even
after deletion of any single regular point (Deletable) and the regular
slopes are distinct. For the actual H-test, a regular index may be
dropped even at its own diagonal; a partner drops exactly its twin.

The Deletable test itself is precisely injectivity of a single linear
map testing all deletions at once. Under the fixed-plane and idempotence
hypotheses it implies actual erasure: in the quotient by the span of
remaining points, every functional applied to the omitted point must
vanish, by precomposing with π and the quotient map. Dual separation
then gives zero quotient class.

Both this deletion test and the full test with a linearly moving direct
block interpolate affinely on any common affine line of middle lists.
The gauge is constant on that line. The tests have fixed codomain and
domain, making it legitimate to use injectivity opens.
