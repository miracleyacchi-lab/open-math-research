# Twelve rows, all a≥65, and the small-axis seam atlas

Strict H3 means 4≤a≤b<c<(a−1)(b−1), L=a+b−2, R=ceil(abc/(L+c)), E=ab−R.

- **M+C: every strict a≥65.** [SIXTYFIVE](SIXTYFIVE.md) adds the low-rank-pivot submersion inequality, refined Hessian bounds, and exact transport. The 695 rational boxes are interval checks, not tensor-rank samples. The earlier all-a≥100 and linear-width proofs cover the rest of these first axes.
- **M+C: every admissible b,c at a=12.** [TWELVE](TWELVE.md) uses [FOUR_SLOTS](FOUR_SLOTS.md) for a genuine shared-variable residue lift, [NEAR12](NEAR12.md) for the bounded lower side, and 1,110 exact maximal-c witnesses after freezing and verifying the narrow selector. [REGRESSION](REGRESSION.md) gives a verified example where the internal-donor algorithm cannot work in any orientation although the rank equality holds.
- **M+C: all c for 12≤a≤24,b≥65.** At b≥600 use the previous all-c proof. Through b=599, c≤L+4 and E≤3b are archived; for L+5≤c≤2L−6 use [NEAR12](NEAR12.md), with the genuine [split ladder](SPLIT_LADDER.md). For c≥2L−5, use [MARKED_ATLAS](MARKED_ATLAS.md) at b≤273 and [NARROW_FANS](NARROW_FANS.md) at b≥274. The actual geometry uses bounded auxiliary differentials, verified interval gates, and actual row/column lifts, not independence of unrelated planes.

In all rank branches a literal full-order minor over the integers gives a grid witness by degree ≤2abc, and dimension count gives the matching generic rank lower bound. The inclusive upper boundary is covered by its separate inherited proof.

**O.** A remaining strict format satisfies 13≤a≤64, E>3b, c≥L+5, and either 13≤a≤24 with b<65 or 25≤a≤64 with b<400a. In particular b<25,600. These are outer conditions only; more archived gates apply. No unrestricted H3, formalization, or official acceptance is claimed.
