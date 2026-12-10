# Square H2 — satellite movement case repair (2026-12-10)

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2.
Starting main df30eb7029b772b05d3aba667d12a9e28d61c7bc; original support blob a05a8c76c6d41ab7614619fc1dd452bfc090f794. Diagnostic CI 48518859818, job 149055998713, reported omega failures in move_left and move_right. Only those proof bodies are modified. The zero-anchor case reduces to jet N i (or j) <= jet N (N-1); the diagonal case is equality; the off-diagonal case uses early_le_jet or early_lt and late >= N*N. Actual support, definitions, rank statement and shared factors are unchanged. No new active module or import. The proof repair is not compiled locally.

Independent exact regression: 650260 movement cases for 1 <= N <= 40, all eight proof branches represented. This is a check, not the universal proof. The general proof is by the explicit cases in the modified Lean source.

For the existing small-odd anchor (9,9,9), r=30, D=1459, replayed the retained 810 factor coordinates (blob 49c5db80d4dc888bbab86681081c266579edc22a) and the original 729-by-810 three-arm tangent matrix over GF(1009). Selected minor determinant = 1008 mod 1009; 729 nonzero pivots and 265356 lower-triangular zeros in a second fraction-free replay. The witness and known mathematical coverage are not new. This run does not assert a Lean certificate or discharge the SmallOddAnchorDispatch input. No dense matrix saved.

Reproduction: python check.py <path to Friedland/Research/2026-12-07/assigned-odd-width-one-and-schur/odd_cont_20261207/full_checks/a9_m9_h3_k3_p1009_trial0.txt>.

Local Lean/lake/elan unavailable, direct Git DNS unavailable. Storage guard executed on the exact changed paths in a minimal Git index built from the pinned original blob and original guard, not a complete repository checkout. Full preflight, kernel replay and official checker not executed here. H1 PR 227367 unchanged in the initial check; official H2 not submitted. No claims of new official acceptance.
