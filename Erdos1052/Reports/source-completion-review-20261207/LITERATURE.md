# Erdős #1052: targeted primary-source audit, 2026-12-07 JST

## Result and scope

No verified primary theorem found in this targeted audit proves finiteness with only the odd repeated component `5^e` fixed and an unrestricted number of ordinary prime factors. This is not an exhaustive nonexistence claim about the literature. The literal target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, with both parities of `e`, `e >= 41`, and all its original filters.

The present agent read the exact target, the complete prior `Reports/h2-general-proof-audit-20261207/LITERATURE.md`, and relevant later ledger entries. The following findings mostly confirm prior records and are not new mathematical progress.

## Primary sources read in this continuation

1. **M. V. Subbarao and L. J. Warren, “Unitary Perfect Numbers,” Canadian Mathematical Bulletin 9 (1966), 147–153.**
   - Original PDF: https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf
   - DOI: https://doi.org/10.4153/CMB-1966-018-4
   - Definition/product identity, Theorem 1, and Theorems 3–4 read directly. Theorem 3: for a fixed positive integer `m`, finitely many UPNs satisfy `2^m || N`. Theorem 4: finitely many UPNs have a fixed total number of distinct prime factors. Neither fixes only `v5(N)`.

2. **S. W. Graham, “Unitary Perfect Numbers with Squarefree Odd Part,” Fibonacci Quarterly 27 (1989), 317–322.**
   - Original PDF: https://www.fq.math.ca/Scanned/27-4/graham.pdf
   - The journal's additional `27-5/graham.pdf` endpoint supplied readable full text; the main theorem and upward-path construction/bounds were read directly. The theorem is exactly: if `2^m s` is UPN and `s` is odd squarefree, then `(m,s)` is `(1,3)`, `(2,15)`, or `(6,1365)`.
   - The proof partitions upward prime paths from Mersenne leaves and controls their abundance products. It does not state fixed-nonsquarefree-kernel finiteness. The repeated-five case requires a new numerical or structural argument.

3. **C. R. Wall, “New Unitary Perfect Numbers Have at Least Nine Odd Components,” Fibonacci Quarterly 26 (1988), 312–317.**
   - Original PDF: https://www.fq.math.ca/Scanned/26-4/wall.pdf
   - Introduction and theorem structure read directly. Any UPN beyond the five known examples has more than eight odd prime-power components. This is a lower complexity bound, not the upper bound needed for finiteness.

4. **Zhongyan Shen and Junjie Zhao, “Unitary Perfect Numbers and Fibonacci Primes” (2025).**
   - Publisher: https://www.tandfonline.com/doi/full/10.1080/00150517.2025.2461642
   - Primary abstract read, not the entire article. It concerns higher-power unitary-divisor equations, especially `sigma*_2(n)-n^2=3n`, and special higher-power divisibility. It does not assert ordinary UPN finiteness.

5. **Tom Maciejewski, arXiv:2605.20475v2, “Bounded-box reductions in the Subbarao–Warren problem for unitary perfect numbers” (24 May 2026).**
   - Original HTML: https://arxiv.org/html/2605.20475v2
   - Abstract, Proposition 1 proof, structural auxiliary-set results, and conditional cyclotomic hypotheses inspected directly. Its proof of Proposition 1 uses `q | p-1 | p^e+1` for odd `e`; for odd `q | p-1`, the correct residue is `p^e+1 = 2 mod q`. Example `(p,e,q)=(7,1,3)` disproves that inference. The proof also imports exponent bounds from a bounded kernel box into a general claim.
   - This is a flaw in the supplied proof of the bridge to 3-Higgs primes, not a proven counterexample to its conclusion. Downstream exclusions relying on that bridge are not imported. The auxiliary-set investigations must be kept logically separate.
   - **Already recorded in the user's research.** Independent reconfirmation only.

## Access limitations, not silently upgraded to verification

- **Takeshi Goto, “Upper Bounds for Unitary Perfect Numbers and Unitary Harmonic Numbers,” Rocky Mountain Journal of Mathematics 37 (2007), 1557–1576.** Author's publication list read: https://www.ma.noda.tus.ac.jp/u/tg/html/list-e.html . Original full article at DOI https://doi.org/10.1216/rmjm/1194275935 remained blocked by the publisher. Secondary sources report `N < 2^(2^k)` for `k=omega(N)`, but this formula was not newly verified from primary pages. The classical fixed-count theorem and the repository's elementary bound already establish the relevant implication.
- **DeBoer (1993)**: not freshly reacquired here. The older general-proof audit had only OCR, but the later `Reports/source-path-dyadic-valuation-20261206/LITERATURE_AUDIT.md` Section 8 records successful full publisher retrieval and refers to `DEBOER_1993.md`. Its verified prior scope is the repeated component `3^2`, with the only result `90`; it is not fixed arbitrary `5^e` finiteness. Retain the later primary audit rather than the older access failure.
- **Hargrave (2026)**: not freshly reacquired in this continuation. The older general-proof audit had failed to retrieve the primary manuscript, but later `Reports/source-path-dyadic-valuation-20261206/LITERATURE_AUDIT.md` and `Reports/h2-uniform-route-audit-20261207/SOURCES.json` record a full primary v2 retrieval, SHA256 `00bd7380e869ecb12d4fb2d0842d71a3e7d56d2bd571bc550dbc490f74e7c870`, including Sections 9.2, 11, and 12. That prior primary verification is retained; the older access failure must not replace it. The primary URL is https://zenodo.org/api/records/24734755/files/unitary-perfect-nearly-squarefree-v2.pdf/content . Prior audit establishes that fixed-X five-source enumeration is existing work, and that the fixed-X binary side, multiple infinite chains, and infinitely many Mersenne leaves remain open in that manuscript. This continuation imports no additional theorem or unverified claim of full H2 coverage.
- Search for “Haghi” produced no matching author theorem. Relevant classic authors include **Peter Hagis, Jr.** His retrieved 1984 primary paper studies unitary *multiperfect* numbers with multiplier `k > 2`: https://www.mathstat.dal.ca/FQ/Scanned/22-2/hagis.pdf . Its lower bounds do not imply H2.

## Exact gap retained

Classical fixed-count finiteness gives `UPNs finite iff omega(N) uniformly bounded`. For H2, `omega(N)=|P|+2`. An unconditional count bound would finish the assigned uniform `a` bound, but a theorem conditional on the count does not provide it.

At fixed `e`, exact balance yields

`F(P) = [2*5^e/(5^e+1)] * [2^a/(2^a+1)]`.

A divergent `a` sequence therefore has a rational abundance limit. Tail convergence does not prohibit that limit. The single smooth-prime-ray irrationality argument was independently reconsidered, then found already proved more strongly in `Research/2026-12-03/switch-rank/README.md` and `Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md`. It is not new. The unresolved arbitrary-forest passage still includes multiple independent rays, branching, and unbounded leaves.

The most relevant verified tools support attacking an **actual structural bound derived from full source balance**, or a **rational-limit obstruction retaining arbitrary-forest primality and source identities**. They do not justify replacing those requirements by a finite search, arbitrary integer labels, bounded syntax, or the invalid 3-Higgs bridge.
