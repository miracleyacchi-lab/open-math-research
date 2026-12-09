# Manual square H2 direction-stratum formalization, 2026-12-10 JST

Exact square H2: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. Not RECT-H2 or RECT-H3. No automation delegation.

New active modules and root imports:
- b82f2ac03dcd9b7490f12f74c6887d1fae3ad70f: TripleDirectionCharts, actual normalized direction parametrizations with 2/1/0 variables and Cramer identities.
- 02ff40d2006b43d4ae2b30904e8edc023e693a52: TripleSecantGeometry, actual secant determinant nonvanishing polynomial (evaluation 32 at six distinct coordinates 0..5), simultaneous generic parabola existence, independent secants, exclusion of shared endpoint for unmarked directions, and ordered lost-cell bound. Also corrected direction chart syntax/commutation and unused marked chart inputs.
- 64bb47dd115cc562bb22c7f05cc17129f18a92b3: TripleUnmarkedCharts, no more than two unordered secants, exact lost set under rescaling, finite pattern and direction-plus-lost-variable count <=4.
- 9a0d50c7d03b68ab3e4c1eee29b264aaf21c2e77: TripleUnmarkedRankCover, combines the above with actual rank-size factorization charts and preserves nonzero contraction under normalization, giving strict projective parameter count < H(2m-H)+4 for unmarked nonzero rank<=H contractions.

These are uncompiled Lean candidates. No claim of kernel acceptance or full H2. New run 48348522473 pending at observation. Earlier 48340524475 build step failed but job not finalized; three attempts at logs returned BlobNotFound/404; no actual error inferred. Local Lean/lake unavailable. Strict build/kernel replay/axiom checks unchanged. Remaining: check and fix these modules against CI, marked/unmarked finite chart union and first-conciseness, multi-equation radial incidence, rank-stratum pair/triple proof integration and all anchors, exact original H2 official checker.

## Actual independent replay

Executed the accompanying check.py twice locally, seed 20261210, prime 1009, m=3..14, 40 attempted configurations each. Exact recorded output:

    accepted heads 441 counts {'marked': 441, 'random': 441, 'one_secant': 441, 'two_secant': 401} total 1724 tensor off-diagonal coordinates 370320 marked off-diagonal coordinates 92760 direction checks 1724

Local SHA256 a68bfe36e95a0dd13c0fd82567cd26958c85e3431af11fbc0c85f2d4626fcdf0; Git blob 986fd8d01d5896ce8508c8c87163a962fdb415bc. This is reproducible finite algebra regression, not generic position coverage or Lean verification. Prior note ae9153e's 1656/348456 numbers have not been independently reproduced; use this run's actual output and off-diagonal count instead of treating the earlier numbers as reproducibly verified. Categories describe construction, not exhaustive incidence strata.

H1 #227367 still open/unmerged, head ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f, 98 changed files, no comments retrieved. Mergeability metadata not stable across reads, no official accepted verdict. No duplicate PR, merge or official write. H2 official submission not complete. All compact sources saved by expected-head nonforce update, active imports atomically included. Whole local repository storage guard unavailable; checked changed blob sizes only. Existing rectangular and Erdos work preserved. Prepublication parent 9a0d50c7d03b68ab3e4c1eee29b264aaf21c2e77.
