# Independent review of the global-source and grammar continuations

2026-12-07 JST. Reviewer `/root/fixed_e`.

This review checks mathematical scope and the stated deductions. It does not constitute Lean verification, exhaustive literature coverage, or a proof of H2.

## 1. Global-source manuscript

Reviewed `/workspace/scratch/82fca10a0566/global_source_attempt.md` in full and independently read the complete underlying `Erdos1052/Reports/global-budget-20261204/PSEUDOFOREST_BALANCE.md` at checkout `adf323564c39540dd8f562672eed03f077ec2d03`. I also read the earlier full global-source and fixed-e limit proofs used for comparison.

### Section 1: exact target and scope — PASS

The target is unchanged, both e parities remain, and e >= 41 and the original exponent filters are retained. The report explicitly calls its work an unsuccessful general proof attempt and does not claim a new finiteness theorem or a complete archive reproof.

### Section 2: full source equations — PASS

The prime-by-prime exact balance gives simple ordinary factors and unique supply. Strictly decreasing children give intrinsic disjoint source forests. The formulas for X,Y, source abundance, and the two complete source-root product equations are correct. Their sufficiency uses the complete prime rows and actual root partition; the report does not substitute the smooth-charge totals alone.

### Section 3: budgets and stress-test family — PASS after a wording correction

The displayed matrix and its rank-one deficit matrix are algebraically correct. Their phase interval is the existing 2^Y < 5^X < 2^(Y+1), not a new independent bound. The report retains the uncontrolled row/child/charge costs in the previously proved estimates.

For e=4q with q prime greater than 18013, all literal e filters do hold: e is even and not divisible by 8; every prohibited e mod 2d = d with v2(d)=2 would require q to be 3, 5, or 7; the three prohibited divisors of e are smaller odd numbers and cannot divide 4q. The factorization into Phi_8(5)=626 and Phi_(8q)(5) is correct.

Requested correction: the original phrase that this packet can have 'arbitrarily complicated descendant forests' could be read as an unproved existence claim. The author replaced it with the precise statement that no uniform bound on its prime-factor count or descendant complexity has been established, and explicitly disclaimed an unbounded admissible family. With that change the section passes.

### Section 4: compactness — PASS

The uniform reciprocal tail follows from a chosen-child path partition and distinct smooth leaf pairs, without a leaf/charge/width bound. X -> infinity implies a,e -> infinity through 2X <= Y <= a and X <= e. Diagonal prime-membership stabilization preserves the local prime rows and unique finite supply. The tail bound gives abundance 2 for the limit. A finite nonempty support cannot have abundance 2 because its largest ordinary prime remains in the denominator.

The manuscript correctly presents exclusion of all such local rational-abundance forests as a sufficient, potentially stronger arithmetic theorem for the unbounded-X branch. It does not claim the converse or equivalence to H2. It correctly retains the possibility of parents escaping to infinity and does not identify limiting roots with true source roots. Single-ray irrationality, analytic transcendence, and local abundance bounds are not incorrectly extended to arbitrary forests.

### Section 5: canonical closure, weak budgets, and equivalence — PASS

The closure is finite because every new ordinary child is strictly smaller, and each distinct prime is expanded once even after a collision. For T equal to the product of both genuine sources and all rows, the factorization identity

2^(B2-a-1) * 5^(B5-e) * product_p p^(m_p-1) = A/2

is exact. Every m_p >= 1 by construction.

I checked the original proof of the weak-budget characterization, including the reciprocal bound, the special role of the smallest parent of 3, the extra-parent bound by the collision excess, the source-factor constants, and the separate a=1/e=1 endpoints. The constants are internally consistent: the collision bound uses D >= 3^E and A/2 < (741/250)(5/4)^(E-1), giving the stated (250/247)(12/5)^(E-1) shortfall. The collision-free sufficient-budget case gives a positive smooth integer A/2 < 2 and therefore exact equality. This is a paper-proof audit; no Lean certification is claimed.

Statement (G) is equivalent to the literal H2 conclusion: with e >= 41, the canonical number has 5 as its unique repeated odd prime, so the weak-budget theorem constructs a number in precisely the required class whenever both budgets are sufficient. Conversely an actual H2 number has exactly its canonical support and the exact sufficient budgets. The equivalence does not silently assume absence of collisions. It remains an unproved reformulation, not a proof of (G).

### Section 6: research priorities — PASS

The proposed priorities preserve full sources, genuine primality, and the distinction between established conditional theorems and missing uniform bounds. They do not invent a proof, claim a probability of success, or assert that finite per-pair computation terminates over all exponent pairs.

## 2. Grammar manuscript

Reviewed `/workspace/scratch/82fca10a0566/grammar_attempt.md` in full, plus its executable `grammar_carry_check.py` and saved JSON result. The earlier `Reports/nested-power-grammar-20261206/PROOF.md` was also read in full to establish the exact inherited hypotheses: its result assumes bounded syntactic complexity J, uses bounded arity for the S-unit step, and does not establish a uniform J from actual source balance.

### Sections 1-2: scope and polynomial degree — PASS

The recursive polynomial evaluates to the actual vertex label, and its two degrees equal the sums of the two nonnegative row exponents. Fixed X bounds the five-variable degree but does not, by that fact alone, bound the number of degree-zero operations. The report does not claim that a genuine full-source family disproves such a possible bound. The reverse antichain series still has unrestricted binary coefficient series.

### Section 3: exact carries — PASS

For R(2)=0, each lower partial sum is divisible by 2^(j+1), because the omitted upper terms are. Thus every carry t_j is integral and 2t_j=t_(j-1)+r_j. Since a=H+Y>H, the lower sum through H is A(2)-1=2^a, giving t_H=2^(Y-1), followed by the stated terminal descent to zero. A fixed terminal carry does not bound all earlier carries.

### Section 4: relaxed family and unbounded carries — PASS

The seed polynomial UZ^2-Z-1 gives the exact integer-label chain 9 -> 17 at a=4,e=1 and has H=2,W=X=1,Y=2,c=0. Label 9=3^2 immediately violates genuine primality and overlaps the five-source prime 3; the report explicitly retains both failures. The padding polynomial Q_n=Z^(2n)-sum_(j<n) Z^j is exactly the displayed n-label pure chain, with total own charge 2n and value (2^(3n)+1)/(2^n+1). For 4 dividing n, all its labels are 1 modulo 5. Its smallest label exceeds the previous largest label, proving distinct integer labels inductively. Ordinary-prime supply is not thereby established and is never claimed.

The low carry identity t_(n-1)=1-A(1) is correct for every integer polynomial A of degree at most n-1 with A(2)=2^n+1. Evaluating the family at Z=1 gives 3 product_i(1-n_i), whose absolute value diverges. The proof therefore establishes unbounded exact integer carries within the explicitly relaxed class, not within actual H2 solutions.

Executed the author's complete checker: PASS at a=4,12,36,108,324,972, with exact rows, integer-label supplier counts, both-source product identity, carry integrality, fixed terminal carries, and the unbounded-carry formula. Output agrees with the saved JSON.

Separately executed a new elementary list-coefficient implementation: five endpoint controls a=4,12,36,108,324; 489 carry-integrality/recurrence steps; direct full relaxed product identities; and 31 further generic signed-polynomial controls n=2,...,32 for the low-carry identity. It obtained successive extension carries -2,10,-98,3466,-370754. The exact implementation was subsequently saved as `/workspace/scratch/82fca10a0566/grammar_independent_check.py`, rerun with unchanged domains, and its output saved as `/workspace/scratch/82fca10a0566/grammar_independent_check.json`. The primary and independent endpoint ranges overlap and must not be added as solution coverage. All controls are composite integer-label examples; there are zero H2 witnesses. The finite checks support the displayed algebra but do not replace its universal proof.

### Section 5: modular pumping — PASS after two clarifications

A fixed affine context iterated consecutively, or a periodic fixed block sampled at consecutive boundaries, with multiplier coprime to the entering prime is a permutation modulo that prime and eventually returns to residue zero. Along a strictly growing genuine-prime path this is impossible. Infinitely many scattered occurrences with uncontrolled contexts between them do not suffice. The parent explicitly requested this consecutiveness/periodicity clarification; the author applied it, and I reread the entire revised Section 5. The report does not infer such a context from fixed degree, repeated tree shape, or an unproved finite-state representation.

Suggested clarification, now applied: congruent contexts modulo a fixed entering prime can suffice if the congruence and a valid continuing run are proved. Isolated repetition of a compressed residue-state does not supply this preservation property. The revised paragraph accurately states that distinction.

### Sections 6-7: applicability and conclusion — PASS

Subexponential coefficient control is not confused with a uniform finite carry alphabet. Rationality of one evaluation is not confused with rationality of the generating function. The single-ray remainder theorem retains its bounded-remainder mechanism; it is not generalized to arbitrary variable frontiers. No generic rooted-tree, bounded-degree, WQO, or finite-grammar finiteness inference is made. The final status correctly remains unsuccessful for unrestricted fixed-X/H2 finiteness.

## 3. Japanese integration README

Read the initial complete draft at `open-math-research/Erdos1052/Reports/source-completion-review-20261207/README.md`, SHA256 `b7215363ecb61ee5551b8e874965f96941cd16a3b7bca717c3a69e0fd458e0b4`. Subsequently reread the complete final mathematical text, including the added grammar-control paragraph, verification scope, and concurrent-star notice. Final reviewed SHA256: `7d6271ef9bab02f0c9523fce1e225742f0c5cce514f56714b8b310b97396936d`.

Mathematical claims and scope: PASS. The exact H2 is distinguished from the original Erdős conjecture; both e parities remain; the optimal-peak equivalence, arbitrary-cut defect formula, signed lower bound, canonical weak-budget equivalence, and rational real-limit warning are accurate. The original paper-only and new verification limitations are preserved. This reviewer did not independently repeat the parent's API status queries or repository census, so this PASS applies to the mathematical wording and scope, not a second verification of those operational facts.

One opening-wording precision was requested from the parent and applied: '全実解に共通する上界以内に途中の欠損を抑える構成順序の存在'. The decisive uniform quantifier was already correct in Section 3; the edit makes it explicit in the opening summary too.

The final grammar paragraph correctly states that the carry 1-P_j(1,5) occurs in the expansion of P_(j+1), so no off-by-one attribution remains. It explicitly states that label 9=3^2 is composite and overlaps the five-source prime 3, that the family is neither unitary perfect nor an H2 counterexample, and that e>=41 and other target exponent conditions fail. It uses the family only to refute a bounded-carry inference from degree and formal source identities. This is the correct scope.

The final concurrent-star paragraph now distinguishes fixed-X chain termination, fixed-X-and-c pure star obstruction, and variable-X signed-destination root count. The verification paragraph distinguishes exact E controls outside H2 from composite-label diagnostics and does not present either as a universal proof. Final mathematical wording and scope: PASS.

## 4. Reviewed version identifiers

- `global_source_attempt.md`: SHA256 `7cb103f671c0914d3dc11377075d523b667d01de39a4df8b3f2d3a5ba7e6d481`.
- `grammar_attempt.md`: final reviewed SHA256 `2557ca5898542e9c75660d6729ce9b63e451c819f404522eecb77e811da9b51f`; the Section 5 revision changed the prior `e8c5e652f4feed27b0a1adb7f3bb25c9f88c5ca8de0c82b6b4b968db6556e1b5` by explicitly requiring consecutive iterations or a periodic block.
- `grammar_carry_check.py`: SHA256 `f30f5196203b0fd82d82d3f8699ca9488581859fdaf9f9a979d15de37eff4d75`.
- `grammar_carry_check.json`: SHA256 `169dee0add5f9071fadd85ded0a014df60b5677547eb019f13d29e14d257acfd`.
- `grammar_independent_check.py`: SHA256 `4cb52a10eac857b0de3c8c86a3077a5284b604f30aa6cbdaabe6267fe5cdd4a6`.
- `grammar_independent_check.json`: SHA256 `7700349fdcf61ef8469f4cc498264cf7305bcd5d6e7d5d6e53b4fefa41ba83c2`.
- Final Japanese `README.md`: SHA256 `7d6271ef9bab02f0c9523fce1e225742f0c5cce514f56714b8b310b97396936d`.

No new Lean run, formal kernel claim, official submission, or general H2 proof results from this review.

## 5. Concurrent star-extension results: scope check

Fetched and read in full `Erdos1052/Reports/star-extensions-20261207/PROOF.md` and `SIGNED_ADDENDUM.md` at main `da7ec8d1763a053f83293594afe495e3856a6104`. Their additions do not conflict with this continuation's residual statements. In particular:

- The arbitrary-width single-star obstruction assumes an actual strict binary inclusion with both X and c fixed; every new row consequently has w=0.
- The at-most-three-added-label chain result is a termination statement for fixed-X or eventually fixed-X nested histories; finitely many c drops and parity changes are allowed and accounted for.
- The signed-destination addendum forces at least two new true roots without fixing X. It does not assume an edit-count cap and does not provide arbitrary support comparability.

I checked the algebraic star proof's congruence/parity branches and the signed quotient/source-gcd argument. No additional scope error was identified. Its numerical checkers and Lean candidates were not rerun. The known c<=2 input is sufficient for the addendum; no stronger cap was silently needed.

None of these results proves extraction of a nested family from every infinite solution family, a bound on unrestricted additions, general fixed-e finiteness, or the absolute H2 bound. No statement in the reviewed attempts asserts those newly settled restricted cases remain open. The parent's README concurrency note was corrected to state the separate X,c versus X-only versus variable-X qualifications above; the complete corrected version was read again and passed.
