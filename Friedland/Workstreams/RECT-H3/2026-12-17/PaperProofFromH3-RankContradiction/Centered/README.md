# CENTERED paper receipt

**M:** [PROOF.md](PROOF.md) independently derives the actual tangent rows, the ordinary/split/anchored packet limits (including the exceptional four-label case), the simultaneous-rank implication on one shared raw configuration, and the official integer-grid bound. It does not use Lean, a rank computation, or a genericity assumption about independently moving kernels. Actual slot feasibility is an explicit hypothesis of the general geometric theorem.

**C:** Both original exact integer programs were re-run in assertion-enabled Python. Their result records are byte-for-byte equal to the archived records; times are not part of the digests.

| Arithmetic branch | Canonical cases | Noncanonical cases with valid certificate | witness digest |
|---|---:|---:|---|
| Quadratic Hall | 156,642 | 4,489 with two senders per window; 6 with three | d6b0165827e4c516885262f765c3dd784e716724ded1eb517101b96bdb174c6a |
| Complement paired | 103,088 | 28,335, including 998 tight slot-capacity cases | ec0e4ce8cb1faafae0b8b8ca8df1cf4b833c6ff659f453c48bafca29cf992013 |
| Total | 259,730 | 32,830 | 292,560 disjoint formats |

The Hall program also replays 48,789 canonical upper endpoints for a different, larger-axis application of its test; these are not counted in this theorem. See [Hall replay](hall-replay.log), [paired replay](paired-replay.log), and [replay commands](replay.sh). Both programs are finite arithmetic checking, not calculations of tangent ranks. In particular, their outputs are not treated as a general-position proof.

**Fixed dependencies and reuse.** Coordinates and conclusions are those of the [integrated proof at line 31](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md#L31), via [TWENTYFIVE, branch 4](https://github.com/miracleyacchi-lab/open-math-research/blob/fc29f194675232a073a87817aef5ecbf99bffc40/Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/PROOF.md#L5-L12). The paired and bounded Hall arithmetic programs, original output logs, and connected paper notes are pinned to 58927f725f961e631b70391e5c009c50cb93fe14. The separate canonical positive-budget theorem is pinned to [e4a9da0519249347ba7059daf27d2121e06b2634](https://github.com/miracleyacchi-lab/open-math-research/blob/e4a9da0519249347ba7059daf27d2121e06b2634/Friedland/Workstreams/RECT-H3/2026-12-15/all-canonical-positive-budgets/PROOF.md) and is reused, not reproved. Further source locators and raw hashes are in ARCHIVAL_SHA256.txt.

**Boundary of this receipt.** For this branch only, the combination of the paper bridge, exact arithmetic, and cited canonical theorem gives the full case rectangle; no extra CENTERED geometric premise has been left behind. This is not a Lean or Left to Solve verification, nor does it audit the independent PROJECTIVE or FORTYEIGHT proofs. The massive unrelated mask and rank computations are not involved.
