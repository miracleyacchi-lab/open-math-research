# Third Gap / Wing a=17 first snapshot
Base: 829faba25ec85742a60c2b2494ac7f7816b2e504.
Official pre-Case3a scope uses that commit's Case3aRootReduction0848.lean,
Git blob ba62d8b27d395d8ad41ec50b71bcefb49ec6e8a9; the shared-spine
high cut still needs a Valid supplier there.

| a,b,c | expected | expected at c+1 | E | 2E | 3b |
| ----- | -------: | --------------: | -: | -: | -: |
| 17,28,46 | 247 | 249 | 229 | 458 | 84 |
| 17,32,50 | 281 | 284 | 263 | 526 | 96 |
| 17,34,52 | 298 | 301 | 280 | 560 | 102 |

All three have 2E>3b, hence are disjoint from the Case3a high hit (whose
necessary guard is 2E≤3b). If Case3a is later installed on the common
baseline, the three live witnesses remain live: their current membership
and Cap imply membership in afterHit after adding the nonmembership just
computed. Cap of the smaller scope follows from Cap of the larger scope
because its hypothesis of membership at c+1 implies old membership.
This is a scope-comparison note, not an extra Lean proof or a Case3a claim.

Accepted geometry and official reduction sources/logs: SHA256SUMS.
Pinned imports and toolchain manifest: INPUT_SHA256SUMS.
Next unverified batch: ThirdWingThinA17Part01, (17,36,54;315),
(17,37,55;324), (17,38,56;332); test live scope before counting a new cut.
