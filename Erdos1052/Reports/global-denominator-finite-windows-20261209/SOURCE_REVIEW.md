# Source and overlap review — 2026-12-09 JST

## Scope

The latest ledger, its source pointer, exact H2 declaration, research workflow and relevant verification records were consulted. The previous continuation reviewed the historical index, 250 ledger headings and a 3176-file inventory with targeted proof reads. This continuation reread the actual inputs listed below and compared the broader prior literature audit. This is not an independent reproof of every archived file or a claim that all worldwide literature has been exhausted. Existing theorems remain credited to their original records.

Official reduction [PR169273](https://github.com/lefttosolve2/open-math-agents/pull/169273) was read again through the GitHub API: merged 2026-12-05 00:05:04 UTC, merge commit `2d4d65e7a174a7b5b4c91becba28b861bb367b9c`. Its structural children remain open in the research ledger. No new official submission or status change was made. [Formal Conjectures #1052](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean) was retrieved and still marks the finiteness question research-open. The public erdosproblems page itself could not be reopened by the search tool on this pass; this failure is not substituted for a fresh direct reading.

## Direct mathematical dependencies and overlap

| Prior record | Reused fact | Additional deduction here |
| --- | --- | --- |
| [UNARY_PATH](../support-cuts-20261204/UNARY_PATH.md), [path-cofactor quotients](../path-cofactor-quotients-20261206/PROOF.md) | Arbitrary-multiplier affine telescoping | Fix x0=1, reduce against r-1, continue the exact denominator through the parity boundary |
| [Denominator persistence and phase return](../denominator-persistence-return-20261208/PROOF.md) | Positive-state divisibility, stable-order criterion, prime return | Full terminal denominator bounds every actual multiplier and the leaf; backward propagation gives a root bound |
| [Exact denominator order](../exact-denominator-order-20261208/PROOF.md) | Good-prime translation and accumulated side-product budget | Finite mod-four windows replace the pure-height term by O(Q*(J5^K)^beta), beta<1/2 |
| [Gap automaton](../../Research/2026-12-02/gap-automaton/README.md), [PATH_PLATEAUS](../support-cuts-20261204/PATH_PLATEAUS.md) | Binary-window injection and earlier finite-state word bounds | Apply windows before a full source period; do not claim a new injection principle |
| [Mod-five compression](../mod5-monotone-compression-20261208/PROOF.md) | Exact residue graph and at most four regular homogeneous mod-four runs | Exact class-word count and aggregate constant 20 |
| [Terminal ray return](../terminal-ray-return-20261207/PROOF.md), [fixed-e source periods](../fixed-e-exact-period-source-20261208/PROOF.md) | Cofactor half-order d, Q_t(2^d) classification, forced period endpoints | Conservative all-E H<3 ord_B(2), then removal of the low-order alternative in the pure terminal-suffix bound |
| [Pure alphabet contraction](../pure-alphabet-contraction-20261208/PROOF.md) | sigma=7/25; 22275-state certificate; word sum <=592726 | Convert the all-height weighted sum to explicit finite-window count <2^(39+ceil(7k/25)); no new matrix computation |
| [Charged denominator fibers](../charged-denominator-fibers-20261207/PROOF.md) | Source c<=2 and exact reconstruction background | Bounded terminal statistic D(E) implies an effective bound through 25 C(e,D)! |
| [Near-correlated rays](../near-correlated-rays-20261208/PROOF.md) | Fixed-data and correlation hypotheses in the separate theorem | None of those hypotheses is inferred from bounded five charge here |

The older general path theorem has H_path << C_*^(5/4) log(2C_*)+(C_*5^W)^(1/3). The present 7/25 estimate concerns the specifically pure source-connected suffix and uses its additional source-prime arithmetic. It does not replace the more general branching/charged theorem. The explicit constant is large and the new estimate need not improve numerical bounds at small parameter values.

## External primary sources and limits

The broader bibliography and access history remain in [source-completion LITERATURE](../source-completion-review-20261207/LITERATURE.md), [source-path LITERATURE_AUDIT](../source-path-dyadic-valuation-20261206/LITERATURE_AUDIT.md), and [uniform-route SOURCES](../h2-uniform-route-audit-20261207/SOURCES.json). The new elementary arguments do not invoke an unverified external finiteness theorem.

1. **M. V. Subbarao and L. J. Warren (1966), Unitary Perfect Numbers**, Canadian Mathematical Bulletin 9, 147–153. [DOI](https://doi.org/10.4153/CMB-1966-018-4), [primary PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf). Reopened on this continuation. Definition and multiplicative identity are the basis of E. Their fixed-v2 and fixed-number-of-prime-factors finiteness theorems do not provide fixed-v5 finiteness.
2. **S. W. Graham (1989), Unitary Perfect Numbers with Squarefree Odd Part**, Fibonacci Quarterly 27, 317–322. [DOI](https://doi.org/10.1080/00150517.1989.12429544), [primary PDF](https://www.fq.math.ca/Scanned/27-5/graham.pdf). Reopened and the path method compared. It classifies the squarefree odd-part case. Its numerical gap is not imported into the repeated-five case.
3. **C. R. Wall (1975), The Fifth Unitary Perfect Number**, Canadian Mathematical Bulletin 18, 115–122. [DOI](https://doi.org/10.4153/CMB-1975-021-9). Primary publisher record retrieved; previously audited together with Wall (1988), [New Unitary Perfect Numbers Have at Least Nine Odd Components](https://www.fq.math.ca/Scanned/26-4/wall.pdf). These discovery/lower-complexity results do not supply the required upper complexity bound.
4. **DeBoer (1993)**. The later full-primary audit, [DEBOER_1993.md](../source-path-dyadic-valuation-20261206/DEBOER_1993.md), supersedes older OCR-only access notes. Its repeated 3^2 result is retained at that scope; no arbitrary 5^e theorem is inferred. This continuation did not independently reread its full primary article.
5. **Takeshi Goto (2007), Upper Bounds for Unitary Perfect Numbers and Unitary Harmonic Numbers**. [DOI](https://doi.org/10.1216/rmjm/1194275935). The prior primary full-text access limitation is retained. No secondary quantitative bound is required or newly imported.
6. **Zhongyan Shen and Junjie Zhao (2025), Unitary Perfect Numbers and Fibonacci Primes**. [Publisher](https://www.tandfonline.com/doi/full/10.1080/00150517.2025.2461642). Prior primary-abstract audit concerned higher-power equations; it did not establish ordinary unitary-perfect finiteness. No fresh full-text claim here.
7. **Tom Maciejewski (2026), Bounded-box reductions in the Subbarao–Warren problem for unitary perfect numbers**, [arXiv:2605.20475v2](https://arxiv.org/abs/2605.20475). Current primary record reopened: last revision 24 May 2026, explicitly no finiteness proof. The previously recorded flaw in its supplied 3-Higgs bridge is not assumed repaired merely by reopening the abstract; no theorem depending on that bridge is imported.
8. **Hargrave (2026), nearly-squarefree manuscript v2**. The later prior audit records primary retrieval and SHA256 `00bd7380e869ecb12d4fb2d0842d71a3e7d56d2bd571bc550dbc490f74e7c870`; see the uniform-route sources and source-path audit above. [Recorded primary URL](https://zenodo.org/api/records/24734755/files/unitary-perfect-nearly-squarefree-v2.pdf/content). Preserve that later audit rather than reverting to earlier inaccessible status. Its fixed-X five-source enumeration is existing work; the unrestricted binary side and infinite-ray/leaf questions remain open in the audited manuscript. No new theorem from it is used here.

A targeted current search for unitary-perfect finiteness, fixed parameters and DeBoer found no verified new primary resolution. This is a search result with stated scope, not a proof of absence. The public AI working report is also explicitly finite-box work; it is not used as a mathematical authority for the present deductions.

## Remaining mathematical tasks

- Bound D(E) from the two exact sources at fixed e, or find a different mechanism implying fixed-e finiteness. The new path theorem does not bound D(E).
- For exact H2, obtain a bound uniform in e as well; fixed-e finiteness alone would not prove the assigned absolute a bound.
- Control source cofactors, side products and branching/charged portions from E. A pure-suffix estimate with an unbounded cofactor is not an unrestricted forest estimate.
- Exclude or control the actually visited stable short-order side denominators. Their occurrence is not contradicted by fixed finite modular screens alone.

The new work is M (paper proof with independent review) plus C (finite exact regression), not a newly accepted K-level Lean theorem. No progress percentage or claim of solving H2 is made.
