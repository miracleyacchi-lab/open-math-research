# Independent structural review

2026-12-07 JST. Reviewer: `/root/even_source`.

## Material read and scope of this review

Read the complete `PROOF.md` and `FIXED_E.md`, the unchanged `TARGET_H2.txt`, the Python verifier, both saved arithmetic-verification outputs, and the exact statement and cutoff recurrence of `ForestCore.bounded_complexity` in the local source `assigned_h2_live_R2.lean` (blob `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`). This review does not claim a new numerical rerun, a Lean kernel check, or a fresh read of every external literature item. The separate independent Node run supplies the independent finite-arithmetic replay.

## Findings

**No substantive mathematical correction was required in the reviewed versions.**

1. **All-positive-E scope is correct.** Unique ordinary supply is valid for every positive exact (E). If an ordinary prime \(p\) divides \(2^{2^r}+1\), it divides \(2^a+1\) for every \(a=2^r u\) with \(u\) odd. Thus each certified closure contradiction excludes an entire stratum \(v_2(a)=r\), without restricting \(u\), \(e\), forest size, or labels. The 47 explicit strata do not furnish a uniform upper bound on \(a\). The report correctly distinguishes \(a=v_2(n)\) from \(r=v_2(a)\).

2. **The certificate lemmas have the required hypotheses.** The Proth argument uses positive odd \(k<2^s\) and the exact minus-one congruence. For every prime divisor of the candidate, that congruence forces a factor \(2^s\) in the multiplicative order; the size condition then excludes a composite candidate. The Pocklington argument correctly forces the complete \(q_i\)-part of \(p-1\) into the order modulo any prime divisor and hence forces \(G\mid d-1\). The verifier checks recursive prime certificates, source divisibility, all used ordinary edges, square witnesses, and distinct suppliers. Ordinary prime 5 is correctly excluded from ordinary-supply contradictions. Partial factorizations suffice.

3. **The reported numerical scope is consistent.** Both saved verifier outputs identify the same certificate SHA256 `110fe979efd08ff9b8a8bfa8668ee81887b7cfa0e853b2bd03971873bd06901c`, the same 47 levels, 48 retained roots, 47 edges, 100 prime certificates, and 28 square plus 19 double-supply witnesses. Theorem 1's listed levels agree with these outputs. Levels 172 and 255 are asserted for all positive \(e\), while 160 and 226 are not newly closed. No unresolved input is reported as a solution.

4. **The harmonic-mean calculation is exact.** Valuations give \(a=\sum h(p)\), \(e-c=\sum w(p)\), and \(d=a-|P|\ge0\). Hence the odd part has rational unitary harmonic mean \((2^a+1)/2^d\), with reduced denominator exactly \(2^d\). The three lower bounds for \(d\) follow from the displayed source chains, and their cases exhaust \(8\nmid e\). This uses no assumption that \(e\) is odd.

5. **The combined exceptional-row bound is a valid inherited-theorem corollary.** Every leaf has multiplier different from 2, so \(T=L+J\) exactly. Charging each counted row by \((h-1)+w\ge1\) proves \(T\le d+e-c\). With \(T\le B\), using the actual \(L\) and \(J_0=B-L\) gives \(2L+J_0=B+L\le2B\). The recurrence in `FIXED_E.md` monotonically dominates the inherited R2 recurrence, including its coefficient \(64(L+1)\), and gives the stated bound on \(\max(a,e)\). The reverse implication \(T\le|P|\le a\) makes the target equivalence valid; it does not prove the uniform count hypothesis.

6. **The necessary pure-\(7\bmod8\) growth is correct.** The exceptional labels in the inherited parity argument are globally at most \(3,q,r_q\), because ordinary supply is global. Pure rows of even height are confined to these labels. The only rows counted by \(Q\) but not \(Q_7\) have height exactly 2, so \(Q\le Q_7+3\). If a source exponent is odd, direct source supply of 3 leaves only the label 3 as a possible exception; the conditional improvement to 1 is correct. Since the number of charged rows is at most \(e-c\), a bounded-\(e\) sequence with \(a\to\infty\) forces \(Q_7\to\infty\). Both parities of \(e\) are covered throughout.

## Prior-work overlap and remaining obligation

The parity mechanism is inherited from `Reports/weighted-forest-alphabet-20261205/PROOF.md`, commit `9b84d2f593b5f5045d41ec36a37db046d9d52a8c`, blob `390d0e073bf6ae19d4dfa6351c71ed7bbe026b6f`. The old modulo-5 unary-path and actual-multiplier-variation reductions also remain conditional; they were not newly proved here. The complementary `fixed_e_continuation.md` records their exact remaining obstruction and does not count the same pure-\(7\bmod8\) integration as another result.

The two reviewed papers maintain the essential boundary: the finite exclusions are unconditional consequences of (E), whereas the explicit complexity bound still needs a uniform count hypothesis. Neither bounded-\(e\) finiteness nor the full assigned H2 follows from the reviewed work.
