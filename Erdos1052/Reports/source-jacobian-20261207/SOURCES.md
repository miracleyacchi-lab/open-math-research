# Sources, continuity, and scope of the literature comparison

2026-12-07 JST.

## 1. Exact research target and baseline

- Research repository: `miracleyacchi-lab/open-math-research`.
- Initial main snapshot: `348fdcd461456f04e40f2b330acefa65075764ce`.
- Initial `Erdos1052/LEDGER.md` Git blob: `5c83009d9c52c98a64d7de2375fd42e6e6116e71`; 1,260,684 characters. It matched the preceding completed turn exactly. A later read at main `527df32ef57eb403355b3fe6dadd386e368cb00f` still matched it exactly. Other concurrent repository work was preserved.
- `Erdos1052/LEDGER_SOURCE.txt`: Git blob `2af18641bc79b67323f67bc34727402349b5560e`, contents `415f59307cc1fdff4b94a752a5bb85cc0a4c4b44` followed by a newline.
- `RESEARCH_WORKFLOW.md` and `VERIFICATION.md` were read in the isolated worktree. This package changes research documents and exact arithmetic controls, not the active Lean verifier or the official submission environment.
- The exact declaration is copied unchanged as `TARGET_H2.txt`, SHA256 `24d71394b6182ab2fc29614713d9ec6a681b0556746590ae44bd7d98c4dba77f`. Its full target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Its source provenance is recorded inside that file. The universal quantifier, even five-exponents, and every saved exclusion remain intact.

## 2. Primary public sources checked or retained

### Original statement and historical primary literature

1. [Thomas F. Bloom, Erdős Problem #1052](https://www.erdosproblems.com/1052). A fresh search retrieval in this continuation returned the primary page's statement and `OPEN` status, with page edit date 28 September 2025. Direct opening failed in the web tool, and the search page was indexed five months earlier. This is not presented as a live editorial status verification on 7 December 2026. It supplies the problem definition; the search did not retrieve a proof of finiteness.
2. M. V. Subbarao and L. J. Warren, [“Unitary Perfect Numbers,” Canadian Mathematical Bulletin 9 (1966), 147–153](https://doi.org/10.4153/CMB-1966-018-4). The primary publisher page was retrieved again in the current search. The definition and historical fixed-component finiteness were audited in the preceding literature report; this turn does not claim a new complete rereading of that paper.
3. C. R. Wall, [“The Fifth Unitary Perfect Number,” Canadian Mathematical Bulletin 18 (1975), 115–122](https://doi.org/10.4153/CMB-1975-021-9). The primary publisher PDF was opened in the preceding continuation. The known value supplies only a positive control with `a=18,e=4`, outside H2. Its complete integer rows and source equations are checked directly in this package.
4. [Formal Conjectures, Erdős problem 1052](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean). The general statement and the saved H2 declaration are distinct objects. No upstream statement marked as a conjecture is treated as a proof, and no new official checker run is claimed.

### Recent paper: version and scope rechecked

5. Tom Maciejewski, [“Bounded-box reductions in the Subbarao–Warren problem for unitary perfect numbers,” arXiv:2605.20475v2](https://arxiv.org/abs/2605.20475v2). The arXiv primary abstract and version history were opened in this turn. They report submission on 19 May 2026, revision v2 on 24 May 2026, and expressly state that the paper does not prove finiteness. Its finite boxes and auxiliary-set target are therefore not used as a universal exponent bound. The earlier detailed audit is retained in `source-completion-review-20261207/LITERATURE.md`; no disputed bridge concerning auxiliary prime sets is used in any new proof here.

The new source-lift, Jacobian, factorization, signature, and artificial-completion results in this package are proved by elementary algebra, inequalities, and full geometric sums. They do not invoke a new external analytic theorem. The previous ESS, primitive-divisor, Chebotarev, and sieve investigations are not invoked with their variable ranks or costs suppressed. Their prior source audit remains available in `prime-source-continuation-20261207/SOURCES.md`.

## 3. Local primary proof comparisons

The following are research records, not independently published external theorems. When used, their statements and necessary arguments are explicitly identified or rederived in the present package.

### Direct inputs

- [All-branches root disk and prime cores](../all-branches-prime-polynomials-20261207/PROOF.md), report commit `813ad7027e43ea18ac9bebb9c1b09afcc4c084db`, proof SHA256 `5ede9cf95ca6d78bc9833d448676b7de3e6bedae6a7ca13298cc5165bde46384`. It gives the strict `ρ<3/2` disk for every true tree and the irreducibility of `P_p(Z,5)` after removing its specialized `Z−1` factors. This is the main input to the new bivariate and cyclotomic statements.
- [Charge-two proof](../charge-two-20261204/PROOF.md), §1. Its exact `X,Y` definitions, source budgets, and `X≥4,Y≥9` consequence are rederived in `SOURCE_LIFT.md` §5, covering odd `e`, `e≡2 (mod 4)`, and `e≡4 (mod 8)`.
- [Previous global arithmetic continuation](../prime-source-continuation-20261207/continuation_global_arithmetic.md). Its pure-subtree positive-real-root argument is reused, with its proof given again in the current cyclotomic classification. Its fixed-rank and unrestricted-degree limitations remain in force.

### Comparisons of method and remaining uniformity gaps

- `root-disk-residual-20261205/PROOF.md`: moving scales, the retained degree and residual costs, and previous degree-independent disks.
- `fractional-unit-disk-antichain-20261205/PROOF.md`: earlier auxiliary unit-disk polynomials and norms, distinguished from the genuine fixed specialization `P_p(2,U)` used here.
- `aggregate-polynomial-root-mass-20261205/PROOF.md` and `cyclotomic-core-ceilings-20261206/PROOF.md`: existing algebraic core and moving-complexity limits.
- `analytic-component-limits-20261206/PROOF.md` and `h2-general-proof-audit-20261207/UNBOUNDED_X.md`: normalized profiles and why a rational limiting value at one point does not force a rational function or finite support.
- `leaf-crt-global-derivative-20261205/PROOF.md`: marked deformations and derivative congruences, distinguished from the present true-degree excess and its absolute leaf-sum estimate.
- `reverse-charge-coefficient-20261206/PROOF.md`, `unit-signature-20261206/PROOF.md`, `terminal-polynomial-20261203/README.md`, and `Research/2026-12-03/rootward-modular-cut/README.md`: prior coefficient, signature, topology, and cut arguments. Their extra bounded-complexity hypotheses are not silently removed.
- `source-completion-review-20261207/GLOBAL_SOURCES.md` and `LITERATURE.md`: prior full-source audit and the canonical-budget obstruction.
- `prime-axis-lock-20261207/PROOF.md`: the previous turn already checked the fresh-prime tail and its scope. This turn does not claim to eliminate that residual class.

The root investigator and three parallel mathematical investigations read the relevant primary manuscripts and compared targeted searches of the research record. This is not a claim to have re-proved every archived declaration, rerun every historical certificate, or exhausted all worldwide literature.

## 4. Scope of the new evidence

The exact numerical controls are supplied as readable standard-library Python. Trial division establishes the small fixed prime witnesses; the finite probe uses an exact Eratosthenes factor table. Integer coefficients and `fractions.Fraction` are used for all reported exact derivatives and identities. No floating root plot is treated as a proof of a disk bound.

The universal proofs remain separate from those finite controls. The artificial-polynomial construction does not preserve all true-row information. The genuine local counterexamples do not complete both sources. The known exact-E control has `e=4`. There is no new H2 witness, no proven global exponent cap, and no new formal acceptance.
