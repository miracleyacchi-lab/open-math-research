# Support-intersection dimension — RECT-H2 stage 12

Original source: 206ad431a75f4703acdeecdc1884b18822918bd3 §3.2 and canonical paper §5. Base b7cf0094c55df10ecc6f647edbb437fdb3bab5b9.

SupportDimension.lean defines the literal subspace cut out by zero column evaluations outside a label set. The subspace intersection is exactly the support intersection; the sum is contained in the union support. The usual finite-dimensional sup/inf formula gives supermodularity. Cardinality symmetry implies discrete convexity by adding two distinct labels. An integer convex sequence with f(0)=0 and f(p)<=p is at or below the diagonal. Consequently every support dimension is at most its cardinality, under the original joint-injectivity, symmetry and dimension premises.

This is the original Hall-preparation argument, not an assumption of the Hall inequality or a proof of the generic geometry that supplies symmetry. The stronger original chord estimate is not needed for the stated support cap. Source candidate pending strict CI; geometric realization, dummy space completion, structured Kronecker rank, and the unconditional endpoint remain open. No official submission. Square workstream untouched.
