# Exact Laurent projection — RECT-H2 stage 7

Original source: 206ad431a75f4703acdeecdc1884b18822918bd3, castling-exact-repair-and-unequal-floors/PROOF.md §3.1. Base e45666efce543e88f488b6d03209f0aef6658d0a.

LaurentProjection.lean identifies the divided difference multiplied by the actual slice, including shared diagonal zeros, factors its separable weights through diagonal matrices, and proves that precisely the square-moment and inverse-moment products survive the original four vanishing moment conditions. It does not assume independence of projected entries or existence of the weighted evaluation bases. The latter and the exact path identifications are separate outstanding proof obligations. Source candidate, strict CI pending. No final H2 claim or official submission. Square workstream untouched.
