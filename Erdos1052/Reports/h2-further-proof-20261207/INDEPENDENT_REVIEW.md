# Independent review of the 47 Fermat-level exclusions

2026-12-07 JST. Reviewer: `/root/continuation_audit`.

## 1. Scope and conclusion

The complete `PROOF.md` and the frozen `certificates.json` were reviewed. The supplied finite data establish the stated 47 exclusions of \(v_2(a)\) for every exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\]

with positive \(a,e\) and a finite set of distinct ordinary primes \(P\subset\mathbb P\setminus\{2,5\}\). There is no bound on the odd multiplier of \(a\), no restriction on the parity of \(e\), and no root-order or complete-factorization hypothesis hidden in this deduction.

This proves a finite collection of exclusions, each applying to infinitely many possible binary exponents. It does not bound all exponents, prove H2, or prove the original Erdős problem.

The unchanged exact H2 declaration was retained. The review does not claim to enumerate all upstream descendants or establish literature-wide novelty. The comparison against the earlier 66-level report is the root's archive comparison; this reviewer independently checked the new data and their mathematical consequence.

## 2. Independent implementation and frozen inputs

The independent verifier is `independent_verify.mjs`. It was written from the JSON schema and certificate data without reading, importing, or translating `verify.py`. It uses Node's standard modules and exact `BigInt` arithmetic only. No probable-prime test, SymPy call, external factorization oracle, or discovery script is used.

The frozen input was checked against SHA-256

`110fe979efd08ff9b8a8bfa8668ee81887b7cfa0e853b2bd03971873bd06901c`.

The observed independent result in `node_verification.json` is **passed**:

| Item | Independently verified count |
|---|---:|
| Excluded levels | 47 |
| Prime certificates | 100 |
| Complete trial-division proofs | 45 |
| Proth proofs | 48 |
| Pocklington proofs | 7 |
| Fermat-root occurrences | 48 |
| Ordinary forcing edges | 47 |
| Ordinary-square terminals | 28 |
| Two-distinct-row collision terminals | 19 |
| Unused prime certificates | 0 |

All prime dependencies were recursively proved, with circular dependencies rejected. Pocklington factors were checked to be distinct and prime, their stated power product was checked to divide the candidate minus one and exceed its square root, and every modular and gcd condition was evaluated exactly. Each Proth certificate was checked for the stated form, positive odd coefficient, strict coefficient bound, and full minus-one congruence. Trial division used an integer inequality \(d^2\le p\), avoiding floating-point square roots.

Each source root was separately checked against \(2^{2^r}\equiv-1\pmod p\); primality was not inferred from source divisibility. Every edge had an already forced parent, a certified ordinary child, and exact divisibility by the parent's successor. Terminal repeated primes were explicitly checked to differ from 2 and 5. For collisions, both parent rows had been forced and their labels were distinct.

The set of all prime certificates equals the recursive dependency closure of the prime labels actually used in the 47 cases. A separate structural trace, starting at the terminal supplier or suppliers and following the forcing edges backward, also used **all 48 roots and all 47 edges**, leaving no unused root or edge. This is a check of unused data in these proofs, not a claim of globally shortest certificates.

## 3. General propagation and valuation argument

If an ordinary prime \(p\) divides \(2^{2^r}+1\), then for every positive \(a=2^r u\) with odd \(u\),

\[
2^a\equiv(-1)^u\equiv-1\pmod p.
\]

Thus \(p\) occurs on the left side of (E), and its absence from the distinguished prime factors on the right forces \(p\in P\). The same valuation reasoning forces an ordinary prime child of every already forced row into \(P\).

For an ordinary prime \(q\), the right side has \(q\)-adic valuation at most one. A square \(q^2\) in one forced successor, or one factor \(q\) in each of two distinct forced successors, gives left-side valuation at least two. This contradiction is unconditional in \(e\). Unknown cofactors cannot undo a positive valuation, so complete successor factorizations are unnecessary.

The proof is therefore valid for arbitrary odd \(u\), rather than merely for the specific exponent \(a=2^r\). Finite limits used while discovering cofactors do not enter this mathematical argument.

## 4. Primality proofs and the one statement correction

The elementary order proof of Proth's criterion is correct. For a candidate \(p=k2^s+1\) with odd \(k<2^s\), the minus-one congruence forces every prime divisor of \(p\) to be 1 modulo \(2^s\). Such a divisor is greater than \(\sqrt p\), contradicting compositeness.

The Pocklington argument is also correct with the usual hypothesis **\(p>1\)**: every certified factor power of the chosen product divides one less than any prime divisor of \(p\), forcing that divisor above \(\sqrt p\). No coprimality between the chosen product and its remaining cofactor is needed. The gcd conditions imply the full corresponding prime-power valuation of each multiplicative order, so they justify every included prime power.

The first manuscript version omitted the explicit \(p>1\) hypothesis in its abstract Pocklington statement. This reviewer requested that it be added: \(p=1\) otherwise satisfies the written modular and divisibility conditions vacuously. All actual JSON candidates already exceed two, and the independent verifier explicitly enforces this, so the correction affects no case or certificate. The hypothesis was added, the corrected statement was reread, and the final manuscript is accepted with this correction.

## 5. Representative cases checked against the data

**Level 298.** The JSON contains \(p=247\cdot2^{302}+1\), Proth witness 3, its level-298 Fermat-root test, and terminal repeated ordinary prime 3. The displayed reduction modulo 9 is correct: \(247\equiv4\) and \(2^{302}\equiv4\pmod9\), giving \(p+1\equiv0\pmod9\).

**Level 172.** The certified root is \(p=20569603303\cdot2^{174}+1\). The certified child is \(q=70647763724641\). The root successor is divisible by both \(13\) and \(q\), and \(q+1\) is divisible by 13. Since the certified primes \(q\) and 13 differ, these checks also imply \(13q\mid p+1\). The distinct forced rows supply 13 twice, with no condition on \(e\).

**Level 255.** The certified root is \(p=629\cdot2^{257}+1\), with certified child \(q=117897412631\). Both successors are divisible by 3 and \(q\mid p+1\). The two parent labels differ. The contradiction again holds for every positive \(e\).

The printed list of 47 excluded levels matches the ordered levels independently verified in the frozen JSON, including 172, 255, and 297.

## 6. Fixed-e companion and provenance limits

`FIXED_E.md` contains the harmonic-mean and exceptional-row consequences written by this reviewer. The identity \(T=L+J\) counts all leaves because a leaf's smooth multiplier equals \(p+1\ge4\). The inequality \(T\le(a-|P|)+(e-c)\), the explicit recurrence with \(2B\) steps under \(T\le B\), and the consequence that bounded-e divergence requires unboundedly many uncharged primes 7 modulo 8 are valid in the stated scopes.

The recurrence depends on the existing forest-complexity theorem, and the modulo-3 exceptional-label mechanism is explicitly inherited. Neither that companion nor this certificate report supplies an upper bound on the exceptional-row count. The 47-level theorem does not use the forest-complexity theorem, the moving-target gcd theorem, or any analytic input.

The bibliography distinguishes directly read primary statements from inaccessible articles or catalogue metadata. No fresh full-text claim is made for DeBoer, Goto, or the Hargrave Zenodo record. The finite arithmetic checks are independent executable verifications, not new Lean kernel proofs or a checked proof of H2.

## 7. Reproducibility hashes

| File | Bytes | Git blob | SHA-256 |
|---|---:|---|---|
| `certificates.json` | 49550 | `4819a1bfdb00f559bb38d37069e9aa843b9ac537` | `110fe979efd08ff9b8a8bfa8668ee81887b7cfa0e853b2bd03971873bd06901c` |
| `independent_verify.mjs` | 12755 | `6498c70359881a68a74be50faca1e326b4436406` | `108571c3c0093c6c4a5b0abbba26167c115bef3e3dfde4a36dd9c56f54509c17` |
| `node_verification.json` | 10227 | `e95e20a01b842dcdf0e548ec1a2825650ceb5b85` | `8dea6eba0272568ae8fee914ae75bfac62212f8c6314d227e44205326dc54b3c` |
| Final `PROOF.md` | 13182 | `64a0f0c7fae9d2759c7e60a97a47c14557d4707d` | `8adea71af9a3999ce74860546c4c74d754b3fba1249aac55a8a6ffd273492baf` |
| Final `FIXED_E.md` | 16862 | `fd9a469d5163b3f31a6a1c667d11c3210777ed26` | `fb7d0d1ee29044f99498e81f218bb8e063989945778d44da5fac111c07e23adb` |

All listed hashes were recomputed locally. The explicit Pocklington-domain correction required no change to the frozen numerical input. No additional mathematical changes are pending in these accepted versions.
