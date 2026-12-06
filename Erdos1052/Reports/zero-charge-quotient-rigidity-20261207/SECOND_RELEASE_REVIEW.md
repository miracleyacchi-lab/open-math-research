# Independent release review: zero-charge quotient rigidity

2026-12-07 JST. **Mathematical review: PASS.** No blocking mathematical defect was found in the integrated proof or its baseline-one companion. This is a review of the stated theorems and their scope, not a claim of a complete H2 solution, a new Lean verification, or worldwide priority.

## Reviewed snapshot

- Main proof: `research/Erdos1052/Reports/zero-charge-quotient-rigidity-20261207/PROOF.md`, SHA256 `3a2fa6d7c1211d3ecd44bc7475cb11b22dbd59afdc967885ada5f1e8fd83f840`.
- Baseline companion: `BASELINE_ONE.md`, SHA256 `20828473b152cf46d8190ec688d1fce3f963bce76122ff6e8392df42726a12b9`.
- Main audit source: SHA256 `779398a64c6d11450bd8b4d0e4a9473423e4913647a62acae9134b5c7e890f9b`.
- Main saved result: SHA256 `ea9588bbe7bd89f18321d62fb59c033acc70dfefbf15a03cb149a90ac5a34e3a`; its embedded source hash matches that exact audit source.
- Starting repository commit: `cfb13a6736fcb84e78910593e96aa79109a06ba4`.

The main proof was read in full, followed by a second reading of its corrected definitions, source corollaries and packet potential. The final placed baseline-one companion was also read in full. The original pure-prefix cap, prime-power-budget, divisibility-transfer and pure-path classification sources had already been read directly during this continuation and were used to check the dependencies.

## 1. Definitions and inherited estimates

The admissibility definition controls ordinary primes only. Powers of 5 remain allowed, and W includes both the direct source valuation and all row valuations. The current wording makes this distinction explicit. The cancellation TF=2^H 5^W and additivity under factorization are correct. The largest-common-descendant argument establishes disjoint complete forests; disjoint source-root sets alone are not substituted for it.

The pure bound C_*<2 is inherited from the recovered pure-prefix report. Its argument applies to any finite complete admissible pure forest and does not need an actual E or an a priori abundance bound. The smallest-child path rule is necessary for the stated branching envelope L(p)=2p(p+2)-1 and is explicitly included in the main proof. The final saved main audit distinguishes 69 unary candidates from 68 primality tests and records 18 recursion states, resolving an earlier one-count wording discrepancy.

The independent three-free bound U_*<4/3 and the individual leaf-path caps have the correct primary internal citations. Reusing those caps after deleting a whole ancestor path is legitimate because the remaining components are complete subtrees.

## 2. Pure normalization and the m=1 boundary

The inequalities 2^(d-1)<Q<2^d, F>=1 and C_*<2 force H=d; no actual-E abundance bound is inserted. Every vertex is then greater than 2^m, and every leaf exponent is greater than m. The odd-baseline tail and the even-baseline mandatory-leaf argument follow with the stated strict inequalities. The first-parent argument is valid for even m>=6 because x=2^(-m) makes x(1-43x)/24 positive.

The four cases in BASELINE_ONE.md are exhaustive. The proof correctly forces 3 and excludes 7 before dividing into cases. Removing the full 3-to-root path preserves completeness of every remaining component.

- The non-11/non-23 first-parent case accounts for 5,17,29,41 individually and yields the lower parent threshold 47.
- At first parent 23, the next unary exponent is even; the h=2 label 91 is composite. A side child has a complete subtree whose smallest possible leaf is 31, so the branching alternative is also above 367.
- At first parent 11, leaf 31 is excluded by its abundance product. If the next parent is not 43, the threshold 175 is safe. The side-child lower bound 31 is deliberately weaker than the actual available lower bound and does not invalidate the estimate.
- After 3,11,43, leaf 127 is likewise excluded. A side subtree has a leaf at least 8191. Unary heights are odd, and the first three labels 85,343,1375 are composite, giving the safe threshold 5503.

The exact maximum of the four whole-forest bounds is 4294967296/2867850279. Its difference below the t=11 target 1024/683 is 3216022528/1958741740557>0. Thus the proof excludes every odd t>=11, not merely the tested values. The t=9 source square and the three surviving closures at t=3,5,7 complete the classification.

The distinction from the earlier pure-path theorem is maintained: branching is allowed initially and removed by the abundance argument. The surviving m=1 quotients remain inadmissible when combined with the denominator source 3; they are local quotient examples, not new E solutions.

## 3. The m=2 bridge and other baseline cases

The m=2 bridge to a unitary-perfect number with squarefree odd part is exact. The quotient forest excludes 3 because F<5/4. Adjoining 3 and using the factor 5 produces N=2^(2t)*5*3*prod(C), and the cancellation identity gives sigma*(N)=2N. The classical theorem therefore forces t=3.

The original primary PDF was independently opened in this review: [S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322](https://www.fq.math.ca/Scanned/27-4/graham.pdf). The theorem on page 317 lists exactly 6,60,87360. Thus the publication's explicit attribution of m=2 to prior work is correct.

For m=2 mod4 with m>=6, signed quotient integrality and the normalized bounds R_->1 and R_+>1/2 are sufficient. The individual dyadic powers have product 1 by additivity, giving a contradiction. The multiplier only needs to be odd.

The m=4 envelope uses the stated selected-path caps, not the looser generic geometric bound. Its exact gap below 256/241 is positive. This safely handles the boundary for which the older high-dyadic first-parent argument alone was not used. All other pure power-of-two baselines are excluded by the stated prime-exponent or parent-divisibility congruences.

## 4. General necessary shape and its limitation

The factorization into new cyclotomic packets is valid even if the denominator source is inadmissible. The factors in the quotient itself are admissible and have disjoint complete forests, which is all the proof needs.

A new even-radical packet has abundance at least 32/17 if pure, whereas the whole pure quotient has abundance below 17/16. If the growing odd exponent has another prime factor, the explicitly constructed new divisor q^(v_q(u)+1)r has radical size two. Thus the reduction to a single prime axis is correct, including the u=1 case.

The exclusion of q=3 is properly justified: height 2M and leaf exponents greater than M force one leaf, hence one component with no branching, so the old path theorem can actually be applied. For q>=5, all new baselines are at least 20. The inherited leaf/parent congruences exclude at least one of any two consecutive layers, forcing a single layer. The extra table condition q=1 mod3 in the even-k, q!=5 case also follows: j is odd, and otherwise m=2 mod3 would make m+1 composite.

The conclusion is a necessary shape and a unique possible multiplier, not a complete existence classification of that shape. The bounds mt<=m^2/4 and the pairwise-disjoint-family bound are correctly separated from an absolute exponent cap. The proof explicitly retains the unexcluded candidates and divisibility-antichain obstruction.

## 5. Section 8: arbitrary charge and source corollaries

The general bound Omega(t)<=2W+1 follows from a legitimate factor chain inside one admissible quotient. Two adjacent zero-charge increments would multiply to a pure admissible quotient with a composite multiplier, impossible under the completed pure theorem. Positive increments cost at least one and charge additivity gives p<=W; the absence of adjacent zeros gives z<=p+1.

All four refinements were independently checked:

1. At m=1 or2, only the first step can be pure; subsequent baselines remain in the excluded odd or 2 mod4 classes. Hence Omega(t)<=W+1.
2. In either excluded baseline class, every increment is positive, giving Omega(t)<=W.
3. With two odd prime axes in mt, the proposed prime ordering really makes every increment positive. The first newly introduced different prime cannot be the unique allowed pure multiplier of the current baseline.
4. At a pure power-of-two baseline at least 4, the first step is positive. Isolated zeros then satisfy z<=p, giving Omega(t)<=2W.

The source corollaries use admissibility of the denominator source only after deriving it from its divisibility into an admissible full source. Charge additivity gives X-X_b exactly. At b=2, X_b=1; the special treatment of the first multiplier 3 yields (15)–(16). At b>=4, b=4 is impossible outright, and for b>=8 the pure bound forces X_b>=1, giving (17)–(18). The u=1 case is now explicitly handled as an empty quotient.

The scope and priority correction for odd-e H2 is appropriate. The prior signed-charge-cores source explicitly gives Omega(u)<=X-4 after additional H2 inputs, so the new source-only Omega(u)<=X and <=X-1 statements are not presented as numerical improvements of that restricted subcase.

## 6. Section 8.2: local packet potential

This extension is valid with the explicit hypothesis b=2^k>=8, u positive odd, t>1 odd, and admissibility only of Q_(bu,t). No whole-quotient abundance bound is required.

For an even-radical packet, if W_d were zero, its own pure-forest bound would conflict with F_d>=512/257>C_*. For a squarefree odd-radical packet, its normalized R is in (1/2,1), while 1<=F_d<=C_*<2. Thus the dyadic power RF_d lies strictly between 1/2 and2 and equals1. The bounds on R then force the leaf 2^(b+1)-1 and its first parent by precisely the same tail comparisons as before. The power-of-two congruences exclude these prime labels. Therefore every selected packet has charge at least one.

The set counted by C(u) is intrinsic to its divisors: even radical size, plus squarefree odd radical size. These classes are disjoint and nested under u|ut. Their cardinality difference is exactly the number of selected new packets, and additivity proves W(Q_(bu,t))>=C(ut)-C(u). The empty-product convention C(1)=1 is consistent with the permanently old divisor1. The potential is the prior M4 potential; the report correctly claims a scope extension, not its invention.

## 7. Computational and release boundaries

The independent baseline verifier was run earlier in this continuation and saved PASS with 46 completely factored quotient controls, including the four nonempty pure examples. Its exact rational and residue checks support the boundary proof. I did not independently rerun the main audit in this release review; I inspected the latest saved result and checked its source digest against the actual source. The main result reports the five envelope values and the corrected counts 18 states,69 unary candidates,68 trial-primality checks.

At this review checkpoint, BASELINE_ONE.md, INDEPENDENT_REVIEW.md, HISTORY_AUDIT.md and TARGET_H2.txt were present in the release directory. The final verification.json manifest had not yet been assembled; it should describe the final file hashes and actual saved outputs, rather than changing the mathematical status. This is a remaining release-packaging item, not a mathematical defect or an additional permission requirement.

No main report file was modified by this reviewer. The proof's open-problem statement and its explicit limits should remain intact in the publication.
