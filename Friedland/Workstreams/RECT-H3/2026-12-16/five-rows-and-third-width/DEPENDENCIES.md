# Frozen dependencies

Paths below are relative to Friedland/Workstreams/RECT-H3 unless linked elsewhere. The complete subproof dependencies with sections are at the heads of FIVE, HIGHER, POLES, TORUS and AXIS_INTEGRATION.

- 1936ed53cae4b34c0c7621bc9674300a962f2525: `2026-12-16/full-second-width-and-small-axis-closure/PROOF.md` (E≤2b, a=5 all c for b≥2600). References in HIGHER and POLES to SECOND mean its adjacent `WIDTHFREE_SECOND.md`.
- 460ee1606f18e241b197b20950df43c90e6314b1: `2026-12-16/core-seam-and-repeated-eigenslot/PROOF.md` (a=5,b≤40 and E=2b+1 at a=6), plus the specific frozen files listed in FIVE and AXIS_INTEGRATION.
- f70b09a79db95ca44c55c0a1eed4457b3b448250: HIGHER uses the contact/charge inputs listed in its statement. The earlier upper-width enclosure is `2026-12-16/linear-outer-width/PROOF.md`.
- 3036d9ffe739d6f428cc646b8c8020516dc39e04: auxiliary normalized local theorems used by TINY and WIDE, and `2026-12-16/small-axis-and-width-free-reductions/FIRST_1000.md`.
- The inclusive upper boundary is `2026-12-16/inclusive-boundary-and-narrower-box/INCLUSIVE_BOUNDARY.md` (pinned as in AXIS_INTEGRATION).

POLES uses HIGHER for its scalar and reserve argument. The proof of HIGHER does not use POLES. The four new regions in PROOF share archived dependencies but the axis-integration package does not assume any of the other three new regions.
