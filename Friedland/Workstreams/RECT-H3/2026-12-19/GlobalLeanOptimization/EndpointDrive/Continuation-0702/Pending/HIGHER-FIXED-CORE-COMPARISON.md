# HIGHER §1: fixed private core and two-contact comparison

Use the accepted `higherTwoPhysicalCell` and `higherTwoContactCell`
from Continuation-0243. For a fixed private record F, the fixed joint
columns are precisely the two marked rows on the private U coordinates.
Let R be their span in the literal physical quotient W. All other joint
columns are scalar evaluations of C on distinct coordinate vectors of
their respective row, so may be set independently when C is a free
comparison record. Their number is q=2|S|+2|I|+2.

The maximal jointly attained rank with this *fixed F* equals
min(dim W, dim R+q). Upper bound: quotient by R; there are only q new
columns. Lower bound: choose linearly independent literal columns
spanning R, extend to a basis of W, and install the first
min(q,dim W-dim R) complementary basis vectors on distinct free cells.
Each such cell is off the marked diagonal and no two prescriptions
conflict (the verified injection). Extend each scalar-row assignment
over unused coordinates arbitrarily. This gives one actual C for the
same fixed quotient and same F.

Consequently, for the local full-rank test the exact extra hypothesis
is dim W-dim R<=q. It is sufficient, but not necessary, to obtain
dim R=min(dim W,2|U|) from the physical private-core joint-rank lemma.
A verified determinant nonzero only when every cell is freely movable
does not establish this condition on any fixed-core fibre. Likewise
the argument requires the scalar entries in this comparison space to
be free, or an explicit lift of these assigned cells to the actual
record. It does not supply the moving Z incidence/main evaluation.
