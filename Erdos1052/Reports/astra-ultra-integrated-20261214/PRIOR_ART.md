# Prior-work reconciliation — Erdős #1052 (2026-12-14 JST)

## Scope and archive snapshot

Research baseline: [open-math-research main at d35436ee](https://github.com/miracleyacchi-lab/open-math-research/tree/d35436ee5217116833757808f9bc419c94bd3b33/Erdos1052). The subtree inventory covers 3,888 tracked paths, including 529 top-level Reports directories; all 1,419 Markdown/text paths (13,994,010 bytes) were scanned for overlapping terminology. The ledger, the deduplication index, recent report inventory, and the closest theorem statements were used to locate dependencies. This is a corpus inventory plus targeted mathematical review, **not** independent reproof of every earlier theorem, audit of every remote branch, or a worldwide priority determination.

| Prior result | Distinction relevant to this checkpoint |
| --- | --- |
| [All-length Fibonacci](../all-length-fibonacci-20261209/PROOF.md) | The abstract interval system admits the sharp Fibonacci growth rate. The extra positive two-step residual is needed to improve it in the actual single-five balance. |
| [Leaf-path contraction](../leaf-path-contraction-20261214/PROOF.md) | Gives stronger polynomial estimates when the five forest has at most two leaves and a smaller-than-Fibonacci rate for two paths. Not superseded in its special domain. |
| [Two complex rays](../two-complex-rays-20261214/PROOF.md) | Includes the relevant one-leaf scope and path estimates. A bound on leaves in the forest of *all* ordinary primes is not a bound on the leaves of the five-source forest alone. |
| [Joint lattice entropy](../joint-lattice-entropy-20261214/PROOF.md), [weighted packet gap](../weighted-packet-gap-20261214/PROOF.md) | Prior pairing and weighting of cyclotomic sources; keep separate the multiplicative transfer budget and actual Hall-style ownership constraints. |
| [Signed order matching](../signed-order-matching-20261214/PROOF.md), [all-divisor packet density](../all-divisor-packet-density-20261214/PROOF.md), [global surplus](../global-surplus-pressure-20261214/PROOF.md) | Existing constraints on mod-3 ownership and cyclotomic divisors. A bounded surplus is not known, and the parity-survivor exponent is not the exponent-height growth rate. |

## Primary and upstream sources

- [Subbarao–Warren, 1966](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/unitary-perfect-numbers/741FD190AF22FFAC67645BCB29324531): evenness and finiteness with fixed 2-component or fixed number of prime factors. Fixed a is not the same as fixed e.
- [Wall, 1975](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/fifth-unitary-perfect-number/B1919CB85AE1D97A7BAD3842B6E2AFB4): fifth known example, preserved as a scope control.
- [Graham, 1989](https://doi.org/10.1080/00150517.1989.12429544): squarefree odd part; does not classify positive unbounded repeated exponents.
- [Maciejewski, arXiv:2605.20475v2](https://arxiv.org/abs/2605.20475v2): bounded-box verification and thinness/prime-branch reduction; explicitly not finiteness of the remaining branch. [Small-power follow-up](https://certxiv.org/abs/certxiv:2611.00005) is a separate result with a conditional bounded-box continuation.
- [Hargrave v2, Zenodo record 24734755](https://zenodo.org/records/24734755), checked against the latest-version API and manuscript: Theorem 1.1 (odd repeated part at most a single square or cube) is reported as Lean-verified. Theorem 1.2 and §9.3 distinguish paper reasoning and computer assistance; §12.2 explicitly keeps the single-five large-exponent cases and general repeated-part cases open. None of these certificates was rebuilt here.
- [Left to Solve original](https://lefttosolve.com/p/Erdos1052.erdos_1052) and [literal H2 with its two published reductions](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2), checked live: original is open; H2 asks for an **absolute** upper bound on a under the stated filters, for both e parities. No assignment, submission, or external moderation action was taken.
