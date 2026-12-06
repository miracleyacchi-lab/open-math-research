# Independent mathematics and review: odd source obstructions

Date: 2026-12-06 JST. Independent reviewer: literature_audit subagent. No GitHub write, publication, Lean run, or claim of solving H2 was made.

## 1. Setting and target boundary

The archived exact H2 definition was re-read from `research/Erdos1052/Research/legacy/phase9/target_H2.txt`. It retains e≥41, the implication `Odd e → e % 6 = 1`, and all listed residue exclusions. In particular even e remains in scope. We work with the exact equation

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\]

where P consists of distinct primes other than 2 and 5. Every ordinary prime has total incoming supply one. The binary source has exponent a=bu with b a power of two and u odd. Fixing b does not bound the odd part u.

The previous dyadic-path report and `ancestor_history_stable_source_cores_original.md` were read. Their path spectrum, stable-root extraction, and existing odd-divisor inheritance are retained prior results. The new Hargrave source already records tameness inheritance and the free-exponent boundary. This note makes no worldwide priority assertion for the elementary deductions below.

## 2. Definitions used in the independent argument

An ordinary prime is a prime outside {2,5}. For an integer T≥1, C(T) contains all ordinary prime factors of T and recursively all ordinary prime factors of p+1 for p already present. It is finite: each added ordinary child is smaller than its parent. Its ordinary demand at q is

\[
s_T(q)=v_q(T)+\sum_{p\in C(T)}v_q(p+1).
\]

T is ordinary-admissible when every such demand equals one. For an admissible source, C(T) is its complete intrinsic forest, with true roots the ordinary factors of T. Set

\[
X(a)=v_5(2^a+1)+\sum_{p\in C(2^a+1)}v_5(p+1).
\]

This definition is meaningful for every exponent, but its equality to the actual transfer X in an E solution uses ordinary admissibility and the complete source forest. It does not impose the other source equation by itself.

For an odd prime q for which ord_q(2) is even, put n(q)=ord_q(2)/2. Then

\[
q\mid2^a+1\iff n(q)\mid a\text{ and }a/n(q)\text{ is odd}.
\tag{A}
\]

If ord_q(2) is odd, q can never be a binary source root. This follows because −1 is the unique order-two element of the field's multiplicative group. Also q∤n(q), since 2n(q) divides q−1.

For odd q and positive odd t, the elementary lifting identity is

\[
v_q(x^t+1)=v_q(x+1)+v_q(t),\qquad q\mid x+1.
\tag{B}
\]

The parity of x is irrelevant. To prove the formula, write x=−1+q^s z with q∤z. An exponent coprime to q leaves the valuation s unchanged by its linear binomial term. Raising to q increases it by exactly one: the linear term has valuation s+1 and all other terms have larger valuation, including the final term because q is odd. Iterate along the q-part of t.

## 3. Exact old-forest boundary test

### Proposition A

Let d have an ordinary-admissible source, let R be its ordinary root set and C=C(2^d+1), and set a=dt with t positive odd. For every internal q∈C\R whose n(q) exists and has the same dyadic part as d, define

\[
\rho_q=\frac{n(q)}{\gcd(n(q),d)}.
\]

Each such ρ_q is odd and greater than one. The following conditions are equivalent:

1. The direct source at a has exactly its old direct multiplicity at every q∈C:
   \(v_q(2^a+1)=v_q(2^d+1)\).
2. Every old root p∈R satisfies p∤t, and every eligible internal q satisfies ρ_q∤t.

These conditions are necessary for a full ordinary-admissible extension. The equivalence concerns the new **direct source demands on old vertices**, not the demands from new ordinary rows.

**Proof.** For p∈R, the old direct valuation is one. Formula (B) gives new valuation 1+v_p(t), proving its condition. For an internal q the old direct valuation is zero. If n(q) does not exist or has the wrong dyadic part, it remains zero at every odd extension. Otherwise (A) activates q exactly when n(q)|dt. Integer divisibility makes this equivalent to ρ_q|t. Since q was not already a root, n(q)∤d and therefore ρ_q>1. The dyadic parts cancel in the gcd, so ρ_q is odd. This proves both implications. ∎

An old internal q retains its old ordinary parent, so activation creates an explicit second supplier. No large source factorization is required to verify that contradiction: the old row and a modular root condition suffice.

The test is not sufficient for full source admissibility. For example the source at d=2 has no ordinary vertices, so its old-forest test is vacuous. The extension a=14 has roots 29 and 113; both successors are divisible by 3, and ordinary capacity fails among the new vertices.

### Background condition

If a fixed admissible background F is disjoint from C and the extension is **required to avoid F**, every q∈F with matching half-order yields the same exclusion ρ_q∤t. The compatibility requirement is essential. For d=2 and F=C(5^2+1)={13,7}, the source at a=6 is internally ordinary-admissible, although ρ_13=3 divides t=3. It fails compatibility with F, not internal source admissibility alone.

### Prime-power consequence

Let t=ell^j with ell an odd prime and j≥0. If an internal or background vertex has ρ_q=ell^s, all j≥s are excluded. If an old ordinary root equals ell, all j≥1 are excluded by direct source multiplicity. A ρ_q containing two distinct primes does not exclude a pure ell-power extension by this test.

This gives a fully proved finite threshold when such a witness has been found. It does not guarantee a witness for every ell, nor a uniform bound for j from this argument alone.

### Exact relative five-charge identity

If the full extension is ordinary-admissible, C is a subset of its closure C_a and all old rows persist. Thus

\[
X(a)=X(d)+\mathbf1_{v_2(d)=1}\,v_5(t)
 +\sum_{p\in C_a\setminus C}v_5(p+1).
\tag{C}
\]

Indeed v_5(2^a+1)=1+v_5(a/2) precisely when v_2(a)=1, and is zero in all other dyadic layers; use (B) with base 4 and the half-order n(5)=2. Therefore a cap X(a)≤B in the layer b=2 implies v_5(t)≤B−X(d). This is a relative charge constraint, not a bound for all odd primes dividing t.

## 4. Every ordinary failure has a one- or two-root certificate

### Proposition B

If 2^a+1 is not ordinary-admissible, there is a positive g with g|a and a/g odd such that every odd multiple of g is inadmissible, witnessed by one of:

- a direct ordinary source square q²;
- one source root p whose intrinsic closure is internally inadmissible;
- two source roots p,r whose individually admissible closures intersect.

In the last two cases one can take g=n(p) or g=lcm(n(p),n(r)), respectively. In the square case put n=n(q), λ=v_q(2^n+1). One can take g=n if λ≥2 and g=nq if λ=1.

**Proof.** Formula (B) shows that a direct square implies one of these stated square generators, and that it odd-quotient divides a. Suppose instead that all ordinary source factors occur once. Apart from the power of 5, the source is a product of distinct ordinary roots.

For positive factors T_i, ordinary admissibility of their product is equivalent to admissibility of each factor and pairwise disjointness of their closures. To see the difficult direction, assume two admissible closures meet and choose their largest common label q. Each closure supplies q once. Two source contributions are counted separately. A source and an ordinary row are different suppliers. Two ordinary parents cannot coincide, since a common parent would be a larger common label. Thus q receives at least two supplies in the product. The converse follows immediately from disjoint row sets.

Apply this factor lemma to the distinct ordinary roots. A failure is therefore a one-root or a two-root obstruction. Their half-orders all have the dyadic part of a. Their lcm odd-quotient divides a and activates the same roots. Every odd multiple retains those roots and all descendants and hence the same contradiction. ∎

The support bound counts roots, not path length or numerical bit size. The complete source factorization is a finite way to extract a witness; once a witness is given, its verification does not need that factorization. A root-square certificate uses a congruence modulo q². A closure certificate uses congruences modulo its root primes and certified ordinary descendant rows. Rows must be counted once per prime label, not once per traversal.

### A source intersection identity

If d_1,d_2 have the same dyadic part and admit a common ordinary-admissible odd extension, then

\[
C(2^{d_1}+1)\cap C(2^{d_2}+1)
=C(2^{\gcd(d_1,d_2)}+1).
\tag{D}
\]

Within the common host, each subsource closure is a union of complete true-root components. A shared vertex must have the same unique true root in both. The common roots divide
gcd(2^{d_1}+1,2^{d_2}+1)=2^{gcd(d_1,d_2)}+1, since the two quotients by the gcd are odd. Their descendant components give exactly the right side. A strict excess in the intersection therefore forbids every odd multiple of lcm(d_1,d_2). This is a convenient reformulation of unique supply, not a claim that arbitrary closures always preserve gcd.

## 5. Concrete finite certificates

The independent checker supplies these controls:

1. **Two roots.** n(13)=6, n(41)=10, and 7 divides both 13+1 and 41+1. Hence every exponent a=30t with t odd fails ordinary capacity. Sources at a=6 and a=10 are each internally admissible. Their joint obstruction is genuinely a two-root test.
2. **Direct multiplicity.** n(13)=6 and 13 divides 2^6+1 only once. Formula (B) shows 13² divides 2^{78t}+1 for every odd t. This is a single modular square certificate.
3. **Prime-power promotion.** The prime 5449 has n(5449)=454, and
   \[
   5449+1=2\cdot5^2\cdot109,\qquad n(109)=18.
   \]
   Therefore the root 5449 forces an ordinary supply to 109, while 109 becomes a direct root in a=454·3^j precisely for j≥2. Thus all those exponents with j≥2 are excluded. The lcm generator is lcm(454,18)=4086.

The third example verifies a partial source certificate. It does **not** assert that the entire source at exponent 454 is admissible, or that this exclusion is new relative to all older computation tables. Neither the example nor the general proposition requires such a claim.

## 6. Independent review of the full proposed PROOF.md

Final reviewed file: `research/Erdos1052/Reports/odd-source-obstructions-20261206/PROOF.md`, 27133 bytes, SHA-256 `d265a2e7e97b2ecc12779c3b02f213828324c87f851932706baf9a330389fe4d`. All sections were read. Relative to the initially read 26458-byte snapshot, the final version adds the exact relative budget identity (15a) and the 5449→109 example; both agree with the independent proofs and checks in Sections 3 and 5 above. The review also includes the explanatory source-transfer identity, the no-carry consequence, and the stronger-prior-bound qualification in Section 7.

### 6.1 General factor lemma and packet rank

The largest-common-label proof in Lemma 1 is valid for arbitrary positive integer factors, including empty ordinary closures and repeated source prime factors. It avoids the error of treating duplicate traversal of one ordinary row as two distinct suppliers. Source valuations themselves do add over factors.

For fixed b=2^k and odd u,

\[
2^{bu}+1=\prod_{d\mid u}\Phi_{2bd}(2).
\]

All divisors must be activated. Applying the factor lemma makes unary admissibility/background tests plus pairwise disjointness necessary and sufficient. The direct term v_5(Q_d) is required in the weight; the empty ordinary closure of Q_1=5 at b=2 is a correct boundary example.

For an ordinary-compatible divisor family exceeding an integer budget B≥0, selecting positive-weight packets until their sum exceeds B needs at most B+1 packets. The selected lcm activates exactly the same witness in every odd multiple. Any new ordinary violation only rejects that extension earlier; if none occurs, all weights still add and cannot cancel. Thus Theorem 3's max(2,B+1) support bound is correct, including B=0. It bounds neither the generator value nor the expanded certificate size. The minimal generator antichain need not be finite.

### 6.2 Packet valuation formula (14)

Let n(p)=bδ. Since p∤n(p), p∤δ. Summing the proposed packet valuations over d|u gives zero if δ∤u, and otherwise

\[
v_p(2^{bδ}+1)+v_p(u/δ).
\]

This is exactly the direct source valuation by (A)–(B). Divisor sums determine individual terms uniquely by induction, proving formula (14). In a legal full host, the higher index δp^j would activate both its packet and δ, so ordinary capacity excludes j≥1. A raw packet need not have primitive root order; the Q_1=Q_3=3 example correctly shows why. The p=5 specialization yields formula (15), with repetitions allowed only in the correct dyadic layer b=2.

### 6.3 Background and exponent assumptions

The initially ambiguous background clause in Theorem 4 was corrected to require compatibility with F. That correction was read in the reviewed version. The prime-power paragraph now explicitly assumes ell is an odd prime and j≥0. The LTE paragraph now assumes an odd prime p and positive odd t, without the unnecessary parity restriction on x. These assumptions are sufficient and correctly scoped.

### 6.4 Finite sieves and the H2 congruence modulus

For a finite list G_0 and an accepted u_0, choosing ell coprime to all list elements preserves every rejection test g∤u_0ell, because any contrary divisibility would imply g|u_0. This is a statement about a fixed finite sieve, not about full admissibility or existence of an E solution.

For the exact archived a-conditions, the maximum listed r is 32, so all powers 2^{r+1} divide 2^33. The other moduli are 6,10,14. Therefore

\[
\operatorname{lcm}(6,10,14,2^{33})=105\cdot2^{33}
\]

is correct. A prime ell≡1 modulo this M preserves the listed numerical a-congruences, and keeping e fixed preserves its listed numerical filters. Dirichlet's theorem supplies infinitely many such primes. The manuscript expressly treats this as a conditional filter-preservation result and does not manufacture H2 solutions.

### 6.5 Moving-root theorem

The hypotheses ell∤u_0, ell>5, and ell larger than every old ordinary root ensure that no old source valuation increases under the prime extension. For 5, formula (15) also proves preservation when the valuation was zero; this point is now explicit in the proof. Empty old root sets are safely covered by the universal wording “larger than every ordinary source root.”

The source quotient is odd, greater than one, and coprime to the old source and to 5, so it contains a new ordinary root. For every new root, n(p)|a_0ell but n(p)∤a_0. The missing odd factor must be ell, hence

\[
ell\mid n(p)/b,\qquad p\ge2b\,ell+1.
\]

Old roots, their complete rows, and the background remain unchanged and were valid. A fresh capacity failure therefore has a source or row contribution tracing to a new root. If capacity remains valid, any additional five charge also lies in new-root components. The theorem correctly allows these large roots to collide at fixed small descendants. For different prime ell, new root sets are disjoint by their source indices, while descendant sets need not be disjoint. No finiteness conclusion follows merely from this dichotomy.

### 6.6 Retained large path and the no-carry consequence

Independent exact trial-factor and modular-order checks confirm that 199, 6520831, 13041661, and 217361 are prime, that n(13041661)=2173610=2·5·217361, and that the three-vertex closure is the displayed path. The 41 closure is {41,7,3} and is disjoint from it. The rational product is exactly

\[
F_{\rm known}=838860800/534708101,
\quad F_{\rm known}-25/16=54070275/8555329616>0.
\]

The direct source contributes at least two factors of 5 and vertex 199 contributes two more, giving X≥4. The exact phase values at X=4 and X=5 are smaller than 64/41 and hence smaller than F_known, proving the stated local X≥6 bound. The strict phase inequality follows because the binary source correction 1+2^{-a} is strictly greater than one.

Writing Y=floor(log_2(5^X)), the inequality F_known>25/16 gives

\[
1<5^{X-2}/2^{Y-4}<32/25<2.
\]

Since X≥4, the partition (1,1,X−2) has positive parts and floor sum 2+2+(Y−4)=Y. Thus R_2(X)≥3 is correct. The text now explicitly retains the stronger prior H2-specific lower bound rather than presenting X≥6 as an improvement to it. This review checks the local arithmetic, not the older computation used for that prior bound. The full source at the large exponent remains unfactored and unverified.

## 7. Reproducible independent checks and their limits

Files: `independent_check.py` and `independent_check.json` in this report directory. Run `python independent_check.py`. The implementation uses exact Python integers, fractions, trial factorization, and modular powers from the standard library. No other agent's checker was read or imported.

| Check | Count/result |
|---|---:|
| Complete source range | 1≤d≤36 |
| Ordinary-admissible source exponents in that range | 1,2,6,10,18,22 |
| Inadmissible sources compressed to ≤2 roots or a source square | 30 |
| Modular verification of extracted certificates at odd multiples | 300 |
| Exact old-forest boundary formula versus direct modular conditions | 300 |
| Nontrivial internal promotion masks in those complete admissible bases | **0** |
| Legal odd-divisor inheritance and exact relative budget identities | 11 each |
| Full packet capacity flags versus direct source demands | 36 |
| Exact packet weight sums in legal full families | 6 |
| Small budget-overflow lcm witnesses | 11 |
| Partial-root prime-power promotion controls for 5449→109 | 13 values of j |
| Large retained path primality, order, rows, and rational phase controls | PASS |

The zero internal-mask count is material: the 300 complete-base tests exercise the old-root multiplicity part but do not give a nonempty complete-base promotion example. The separate 5449→109 control tests the promotion threshold using a partial root certificate and does not claim that its entire base source is legal. The universal promotion statement is proved in Section 3, not extrapolated from those finite tests.

Certificate verification does not construct or factor the full integer 2^a+1 at the large witness exponents; it checks modular activation of the certified root primes, their ordinary closures, or an explicit source square. These tests establish no infinite solution family, no universal obstruction-index bound, and no Lean certification.

## 8. Final conclusion

**Mathematical review verdict for the stated snapshot: PASS.** The identified background-compatibility ambiguity and the small assumption clarifications were corrected and re-read. The packet criterion, support bound, exact valuation formula, fixed-forest exclusions, H2 modulus, moving-root theorem, and the large-path phase/no-carry deductions are valid with their stated scope.

The exact old-boundary proposition and the one-/two-root certificate theorem above are fully proved elementary formulations. They provide finite, checkable exclusions for all odd multiples and, when the ratio is a prime power, an entire tail of prime-power extensions. They do not show that such a ratio or collision must occur for every sufficiently large new odd prime. That uniform moving-root exclusion remains the substantive gap in fixed-dyadic, bounded-X escape, and the original H2 remains open.

## 9. Final README and artifact checks

The Japanese README was read in full and its requested final clarifications were then re-read. Final README: 15369 bytes; SHA-256 `11bd6292d6bd602f09f649a957b6a581e7cb480fd9f54059b73fefec23e0c99e`.

It correctly distinguishes a source's ordinary capacity from the full E equation; the certificate support bound from a bound on indices or labels; a finite divisibility sieve from full admissibility; and the local retained-path inequalities from stronger pre-existing H2 restrictions. It states that the large source remains unchecked and that no Lean execution has been performed. It explicitly records that the complete small admissible sources supplied no nontrivial internal-promotion mask, and treats 5449→109 as a partial certificate.

The final wording explicitly gives a,e≥1, restricts the unit-demand equality to q∈C(T), makes B nonnegative, and assumes an admissible/background-compatible/budget-compliant old source before invoking the moving-root consequence. Its large prime ell is chosen above 5, u_0, and all old roots, which is more than sufficient for the theorem's hypotheses. The title now says the odd part of the source exponent, avoiding an unintended restriction to odd a.

The displayed primary-checker counts were compared with `audit-result.json`: 1296 arbitrary packet subsets, 240 full-family/background flags, 2160 budget decisions, 2036 extracted certificates, 14147 odd-multiple inheritance checks, 2040 packet-valuation comparisons, and three known E controls all agree. This was a result-record consistency check; the root agent separately reran that checker. The independent checker described in Section 7 was executed by this reviewer.

Final independent artifact hashes:

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `independent_check.py` | 12611 | `45c6b09bd669e7e2db877863343adf374493ddf5adf8a6639c0a318e1bfe259a` |
| `independent_check.json` | 13510 | `17e690a9cb9aab89881ac242a36cc93672b3e1cc7fb89d807f68ce78b9263d50` |

**Final publication review: PASS for the final PROOF and README snapshots identified above.** No outstanding mathematical correction remains. This verdict does not certify the unfactored large source or close the original H2.
