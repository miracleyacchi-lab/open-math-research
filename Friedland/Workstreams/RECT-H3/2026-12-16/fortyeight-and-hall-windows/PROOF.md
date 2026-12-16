# First axis 48 and Hall-window closure

Use strict rectangular H3, 4≤a≤b<c<(a−1)(b−1), with L=a+b−2, t=c−L, R=ceil(abc/(L+c)), E=ab−R.

- **M+C: every admissible b,c for a≥48.** [FORTYEIGHT](FORTYEIGHT.md) uses actual mixed selections, strengthened exterior transport and exact interval inequalities. The replay checks 395 gate groups and 1,439 covering rational boxes. It does not sample full tensor ranks. It joins the previously proved a≥65 and large-b results.
- **M+C: width-free low-gap theorem for a≥25.** [HALL_WINDOW](HALL_WINDOW.md) and [NARROW_WINDOW](NARROW_WINDOW.md) cover all t≥5 satisfying 3t≤b or t²+(a+3)t≤2(a−7)L, in particular every t with t²≤ab. The proof couples integral Hall windows to genuine split and anchored packets. The finite scalar complement uses 48,789 endpoint checks and 161,137 triples and no ambient rank replay. Gaps t=1..4 have separate existing proofs.
- **M+C: entire lower side of the second seam if 25≤a≤47 and a≤b<4a.** [CENTERED](CENTERED.md) proves 5≤t≤L−6, using actual derivative lists and opposing slot loads on the two incoming packets. On the finite complement not covered by the earlier window, 28,335 allocations are checked exactly after the canonical test. These are sufficient conditions for the one common tangent family, not isolated receiver experiments.

In these ranges an actual literal full-order minor gives the integer-grid witness by degree at most 2abc and coordinatewise interpolation. The generic rank lower bound is the dimension count. The inclusive upper boundary remains separately covered.

**O.** The remaining strict H3 cases satisfy 13≤a≤47, E>3b and t≥5, with b<65 for a≤24 and b<400a for a≥25. Thus b<18,800. For 25≤a≤47 they also fail both Hall-window inequalities, and if b<4a they require c≥2L−5. These are enclosing restrictions, not a claim that every format inside is open. Full H3 and unrestricted Gale exclusion are not yet obtained.
