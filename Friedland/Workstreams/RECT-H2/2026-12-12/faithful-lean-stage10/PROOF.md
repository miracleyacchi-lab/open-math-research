# Actual normal projection — RECT-H2 stage 10

Original source: 206ad431a75f4703acdeecdc1884b18822918bd3 §3.1 and canonical paper §5. Base 01118f650fe8d123aaec2a81d3329f27ff6b183e.

ActualNormalProjection.lean preserves the actual owner-label map and second/third factors. It identifies the evaluated slices as Y F_i Z^T, derives the Loewner identity from genuine partial tangent columns (including the diagonal), proves the two-sided projected equation at nonzero epsilon, and derives both additional first moments at epsilon=0. The eventual projected rank witness and the kernel bases still have to be supplied by the paper's preceding constructions. Source candidate, strict CI pending, no unconditional H2 or official submission. No change to square modules/runner.
