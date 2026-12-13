# Unequal quotients and a direct residual bound for rectangular H2

The target is [the registered H2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean). This extension uses [the shared-pole argument, sections 4 and 5](../../../RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md) and the earlier local path criterion. It gives unconditional theorems on explicit subdomains and a conditional implication to the official goal.

## The missing unequal-quotient branch

Let $5≤b$, $b+2≤c<2(b-1)$, $r=⌈3bc/(b+c+1)⌉$, $u=2b-r$, $k=2r-3b$, $R=r-c$ and $J=3c-2r$. By `global_path_parameters` all four counts are positive and $uJ≤2Rk$. The existing ordered and reverse path witnesses handle all unequal quotients except $k≤u$ and $R<J$. Here $u<2k$ and $J≤2R$. The left lengths are one or two, and the $J-R$ singleton nodes inject into the $R$ right groups of four.

[BinaryDetector.lean](../../../../../ResearchVerification/Friedland/RectH2/BinaryDetector.lean) uses the existing triangular chart with its genuine inverse. Give each singleton unit extra weight in the high group to which it is assigned. On a high group and its optional singleton, write $Y_j$ for a row of the unknown times the right projection. The zero and first moments of every row vanish on this fibre. The inverse moment of row zero vanishes by the first equation of the paired block. The diagonal equation for a length-two group reads $Y_0(x)=-x^3Y_1(x)$. Hence the moments of $Y_1$ vanish at powers 0 and 1 directly and at 2, 3, 4 by substitution. At most five distinct nonzero nodes occur. Vandermonde injectivity forces both rows to vanish. For length one, the diagonal equation already gives zero. The inverse identity then gives the original unknown as zero.

Only the construction of an injective regular chart used the old path-length cap. The detector versions of the original six downstream lemmas carry this chart through the same generic minimum, scalar tests, joint chart, residual elimination and tangent deformation. The bound on dimension follows from `reverse_budget` and the original slack inequality. The theorem `all_unequal` includes the finite-grid transfer and covers every unequal quotient under the stated nonadjacent hypotheses. The existing adjacent proof is unchanged.

## A common quotient

For $d=⌊u/k⌋=⌊R/J⌋$, put $A=u\bmod k$, $B=R\bmod J$, $D=J-B$. With balanced lengths, only a high left group and a low right group have a positive length difference. Each such difference is one. The old local path theorem therefore applies when $AD≤r$. [DirectCapacity.lean](../../../../../ResearchVerification/Friedland/RectH2/DirectCapacity.lean) proves this as `equal_capacity`. The same computation at floor zero uses $AD≤p$ for an unbalanced local chart with $p$ owned labels, by the signed count identities.

The final `exact_of_repair_gates` still requires two arguments.

1. Outside the strip $26b<15r$ and $4r<7b$, prove the witness for the remaining common quotients with positive remainders, $AD>r$, excluding `DirectSimpleCase`.
2. On a local `NarrowChart` with `Unbalanced`, prove the partial witness for $AD>p$.

The optional [count script](check_counts.py) classifies the 124,256 pairs with $5≤b≤500$ and $b+2≤c<2(b-1)$. Beyond the earlier direct branch, 453 satisfy the unequal case and 9,195 the common-quotient bound. The script is diagnostic only. Neither Lean theorem assumes an upper bound on $b$.

## Reproduction

Run `python3 scripts/friedland_compact_body.py rect-repair /tmp/RectNew.lean` from a fresh checkout with a new output path. The original sliced modules use the unchanged manifest. The two new modules are included in full with their hashes in [extension.json](extension.json). The resulting body has 510,401 bytes and SHA-256 `71e00b8ce22200d549d804f7db55f90f952477507351d717ce3b0d38a4798525`. The upstream restricted code scan passed. The proof contains no official solution declaration.

All nine axiom reports of the two new modules passed against the previously checked compact base. A separate build of the complete generated file succeeded using Lean 4.33.1 with one worker, `-DautoImplicit=false` and `-DwarningAsError=true` in 196.1 seconds, with 3,858,532 KiB peak sampled anonymous memory.

The independent leanchecker replay of the complete generated module passed in 47.4 seconds. This check applies to the exported dependency closure. The full active project and the official checker are separate checks.

A separate module importing the generated file copied the official H2 definition verbatim from the blob in TARGETS.json. It verified equality with `ResearchVerification.Friedland.RectH2.H2Exact` by `rfl`. The endpoint axiom audit returned only `propext`, `Classical.choice` and `Quot.sound`. The hypotheses of the endpoint remain arguments.
