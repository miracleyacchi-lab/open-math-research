# Exact assigned H2: 47 additional Fermat-level exclusions

2026-12-07 JST.

**Result:** the 47 exclusions below are proved for every positive exact balance (E), with no bound on either exponent, the odd part of the binary exponent, the number of primes, or the forest. They include two previously unresolved levels, 172 and 255. They do **not** prove the uniform bound required by H2.

The exact assigned identifier remains
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.
The unchanged declaration is included in [TARGET_H2.txt](TARGET_H2.txt), Git blob b9ea54b770ec502f2dc5884bfa3e4178546b9985. Even \(e\) is included and \(e\ge41\). The fresh starting ledger was 0b6f8e19183802be73f30d2cbecc7dfc6bbea498, at main commit 49dfa5bda75c1292b597832be3d9379ed29db6ed. No current signed-in assignment lease or new upstream theorem status is asserted.

## 1. Definitions and exact scope

For a positive integer \(z\), \(v_q(z)\) is the exponent of the prime \(q\) in \(z\). A divisor \(d\mid n\) is unitary if \(\gcd(d,n/d)=1\); the sum of such divisors is \(\sigma^*(n)\). The multiplicative identity

\[
\sigma^*(\prod q^{b_q})=\prod(q^{b_q}+1)
\]

turns the assigned hypothesis into the following equation, with
\(n=2^a5^e\prod_{p\in P}p\), \(a,e\ge1\), and \(P\) a finite set of distinct primes outside \(\{2,5\}\):

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Here \(a=v_2(n)\). The level excluded below is

\[
r=v_2(a),
\]

not \(a\) itself. An *ordinary prime* means a prime other than 2 and 5. All conclusions in Sections 2–6 assume only positive (E), so they apply to every member of the narrower literal H2 class.

Let \(S\) be the following explicitly listed set:

\[
\begin{split}
S=\{&
172,255,284,286,287,297,298,299,316,329,334,338,\\
&343,353,370,375,376,398,416,417,425,431,452,459,\\
&468,480,517,544,547,556,569,579,600,620,635,637,\\
&642,666,667,692,723,744,851,885,931,943,971\}.
\end{split} \tag{1}
\]

### Theorem 1

Every positive exact balance (E) satisfies

\[
\boxed{v_2(a)\notin S.} \tag{2}
\]

This is an additional finite set of forbidden levels, each representing infinitely many binary exponents. It gives no maximum permitted value of \(a\) or \(r\).

## 2. Unique ordinary supply

For every ordinary prime \(q\), the valuation of the right side of (E) is either zero or one:

\[
v_q\!\left(2^{a+1}5^e\prod_{p\in P}p\right)
=\begin{cases}1,&q\in P,\\0,&q\notin P.\end{cases}
\]

Consequently:

1. An ordinary prime dividing either source \(2^a+1\) or \(5^e+1\) belongs to \(P\).
2. If \(p\in P\) and an ordinary prime \(q\mid p+1\), then \(q\in P\).
3. If a forced \(p\in P\) has \(q^2\mid p+1\), equation (E) is impossible.
4. If two distinct forced labels \(p,t\in P\) have \(q\mid p+1\) and \(q\mid t+1\), equation (E) is impossible.
5. If an ordinary \(q\) divides a source and also a forced row \(p+1\), equation (E) is impossible.

The last three statements follow because the left-hand valuation at \(q\) would be at least two. Only the displayed factors are needed; unknown cofactors can only increase that valuation.

In particular, a verified finite portion of the ordinary-prime closure suffices for a contradiction. No complete factorization of a huge Fermat number, source, or successor is required.

## 3. Transfer from a Fermat divisor to an entire exponent stratum

Write

\[
F_r=2^{2^r}+1.
\]

Suppose an ordinary prime \(p\) satisfies

\[
2^{2^r}\equiv-1\pmod p. \tag{3}
\]

For an arbitrary positive \(a\) with \(v_2(a)=r\), write \(a=2^r u\) with \(u\) odd. Then

\[
2^a=(2^{2^r})^u\equiv(-1)^u\equiv-1\pmod p.
\]

Thus \(p\mid2^a+1\), and Section 2 forces \(p\in P\). Following any certified chain \(p\to q\), meaning that both labels are ordinary primes and \(q\mid p+1\), forces every visited label into \(P\). A terminal square or double supply contradicts (E).

This proves Theorem 1 once the finite numerical premises are established for each \(r\in S\). The verification below establishes precisely those premises. It never constructs or searches over the arbitrary odd integer \(u\).

## 4. Exact primality certificates

The finite proof uses three elementary, deterministic forms of certificate.

### 4.1 Complete trial division

For a listed \(p\le10^7\), test all integers \(2\le d\le\lfloor\sqrt p\rfloor\). If none divides \(p\), and \(p\ge2\), \(p\) is prime. The verifier uses the exact integer square root. The threshold is only a choice of proof method; it is not a bound imposed on actual primes or solutions.

### 4.2 Proth certificates

Let \(p=k2^s+1\), where \(k\) is positive odd, \(s\ge1\), and \(k<2^s\). Suppose an explicitly supplied \(b\) satisfies

\[
b^{(p-1)/2}\equiv-1\pmod p. \tag{4}
\]

Then \(p\) is prime.

**Proof.** Let \(q\) be a prime divisor of \(p\). The congruence implies \(q\nmid b\), and the multiplicative order \(d\) of \(b\) modulo \(q\) divides \(p-1=k2^s\) but does not divide \((p-1)/2=k2^{s-1}\). Therefore \(v_2(d)=s\), so \(2^s\mid q-1\) and \(q\ge2^s+1\). But \(k<2^s\) implies \(p<2^{2s}\), hence \(q>\sqrt p\). A composite \(p\) has a prime divisor at most its square root, a contradiction. \(\square\)

All 48 retained Fermat-root occurrences have such a certificate. A divisibility test alone would not prove primality; (4) and its size hypotheses are checked separately.

### 4.3 Pocklington certificates

Let \(p>1\) be an integer. Let the distinct already certified primes \(q_i\) and positive integers \(t_i\) satisfy

\[
G=\prod_i q_i^{t_i}\mid p-1,\qquad G^2>p.
\]

For each \(q_i\), supply an integer \(b_i\) with

\[
b_i^{p-1}\equiv1\pmod p,\qquad
\gcd\!\left(b_i^{(p-1)/q_i}-1,p\right)=1. \tag{5}
\]

Then \(p\) is prime.

**Proof.** For any prime divisor \(d\mid p\), the second condition in (5) implies that the order of \(b_i\) modulo \(d\) does not divide \((p-1)/q_i\), whereas the first says it divides \(p-1\). Its \(q_i\)-adic valuation is consequently the full \(v_{q_i}(p-1)\), which is at least \(t_i\). Thus every \(q_i^{t_i}\mid d-1\), and, since the \(q_i\) are distinct, \(G\mid d-1\). Hence \(d>G>\sqrt p\), again impossible for a composite \(p\). \(\square\)

All recursive certificates refer only to smaller integers. The dependency graph therefore terminates at directly verified primes. No probable-prime assertion is used by either final verifier.

## 5. Three representative complete contradictions

### 5.1 Level 298: one successor contains an ordinary square

Set

\[
p=247\cdot2^{302}+1.
\]

The attached certificate establishes the exact congruences

\[
3^{247\cdot2^{301}}\equiv-1\pmod p,\qquad
2^{2^{298}}\equiv-1\pmod p.
\]

The first proves primality by Section 4.2, and the second proves \(p\mid F_{298}\).
Also \(247\equiv4\pmod9\) and \(2^{302}\equiv4\pmod9\), so

\[
p+1\equiv4\cdot4+2\equiv0\pmod9.
\]

If \(v_2(a)=298\), Section 3 forces \(p\in P\); then \(9\) divides the left side of (E), while its 3-adic valuation on the right is at most one. Contradiction.

For reproducibility the two large congruences are evaluated by modular exponentiation. Their exponent descriptions have only hundreds of bits; the computation never constructs the integer \(2^{2^{298}}\).

### 5.2 Previously unresolved level 172: repeated supply of 13

Set

\[
p=20569603303\cdot2^{174}+1,\qquad q=70647763724641.
\]

The certificates prove both numbers prime and verify

\[
p\mid F_{172},\qquad 13q\mid p+1,\qquad 13\mid q+1.
\]

If \(v_2(a)=172\), both \(p\) and \(q\) belong to \(P\). Since \(p\ne q\), the two distinct factors \(p+1\) and \(q+1\) supply 13 twice. This excludes level 172 for every positive \(e\), improving the earlier partial exclusion that assumed \(e\equiv2\pmod4\).

### 5.3 Previously unresolved level 255: repeated supply of 3

Set

\[
p=629\cdot2^{257}+1,\qquad q=117897412631.
\]

The certificates prove their primality and establish

\[
p\mid F_{255},\qquad q\mid p+1,\qquad
3\mid p+1,\qquad3\mid q+1.
\]

For \(v_2(a)=255\), the two distinct forced rows again give 3-adic valuation at least two. This excludes all positive \(e\).

Every other case in (1) follows the same Section 3 argument with the exact roots, edges, and terminal witness in the certificate file.

## 6. Finite proof data and independent checks

The frozen [certificates.json](certificates.json) has SHA256

110fe979efd08ff9b8a8bfa8668ee81887b7cfa0e853b2bd03971873bd06901c.

It contains 47 cases, 48 retained source-root occurrences, 47 necessary ordinary edges, and 100 distinct prime certificates. Of those prime certificates, 45 are complete trial-division certificates, 48 are Proth certificates, and 7 are Pocklington certificates. The terminal contradictions comprise 28 ordinary-square witnesses and 19 double-supply witnesses.

[verify.py](verify.py) uses only Python's standard library. It verifies every prime certificate, every source congruence (3), every ordinary edge, the distinctness of the two terminal suppliers, and every ordinary-square or double-supply obstruction. Its exact output is [python_verification.json](python_verification.json).

The independent Node BigInt verifier and its output are provided separately. The manifest records their observed status. These are finite arithmetic verifications of the premises of the general paper proof. No new Lean kernel run or full Lean proof of H2 is claimed.

The source of candidate Fermat factors is the primary [Fermat Search factor list](https://www.fermatsearch.org/factors/faclist.php). The final proof does not trust that table's assertions of primality or divisibility; both are independently certified. The coefficients \(k\) and exponents \(s\) were used to reconstruct each proposed integer \(k2^s+1\), rather than trusting the displayed decimal expansion.

## 7. Comparison with the earlier record and unresolved inputs

The earlier [36–275 report](https://github.com/miracleyacchi-lab/open-math-research/blob/e41f8a811c3159724dc897df791a70fe95e15b73/Erdos1052/Research/2026-12-05/fermat-levels-36-275/README.md), blob 057a3494155329da7d89b7dacdcba7a3d3b0dcb9, already excluded 66 levels. None of those 66 is counted in (1).

The present input consists of the 48 levels with displayed candidate factors in the selected table interval \(275<r\le1000\), together with the four old unresolved levels 160, 172, 226, 255. There are 57 input rows across these 52 levels. The proof closes 45 of the 48 higher levels and two of the four old unresolved levels. The remaining tested levels are

\[
160,\ 226,\ 301,\ 380,\ 906.
\]

“Unresolved” means that this finite collection of certified partial factorizations did not produce a contradiction. It does not mean that any corresponding exact (E) or H2 solution exists. The inherited conditional exclusions of 160 and 226 when \(e\equiv4\pmod8\) remain valid and are not new results of this report.

Diagnostic factorization used SymPy and two finite effort limits. Composite or unknown cofactors were never treated as primes; every label needed by the final proof has one of the exact certificates in Section 4. Limits used by discovery are not assumptions of Theorem 1. Full diagnostic inputs and scripts are included for provenance; the two final verifiers need only the frozen certificate.

## 8. What this proves about the assigned H2

The literal H2 seeks one absolute \(A\) with \(a\le A\) for every admissible \(n\). Theorem 1 eliminates infinitely many exponents in each of 47 specified strata; it does not eliminate all remaining strata and does not restrict the odd multiplier \(u\) in the permitted strata.

The separately supplied [FIXED_E.md](FIXED_E.md) proves:

* an exact formula for the denominator of the odd part's unitary harmonic mean;
* the identity combining actual leaves and actual internal exceptional rows;
* an explicit bound conditional on their combined count;
* the necessary growth of uncharged primes \(p\equiv7\pmod8\) in any bounded-\(e\), unbounded-\(a\) family.

The bound on that count remains unproved. The new finite exclusions do not bound the transfer parameter \(X\). Fixed-\(e\) finiteness and unrestricted \(X\) therefore remain the two open obligations of the transfer-based approach. No conditional result is substituted for either obligation, and no official completion or proof submission is made.

## References and dependency scope

1. Exact target, blob b9ea54b770ec502f2dc5884bfa3e4178546b9985, reproduced verbatim.
2. Earlier exact-balance normalization and proof-boundary report, [assigned-h2-proof-audit-20261207](https://github.com/miracleyacchi-lab/open-math-research/tree/b0eacd8b50527a111f868485f59deda68248a225/Erdos1052/Reports/assigned-h2-proof-audit-20261207).
3. Earlier 66 Fermat-level exclusions, linked in Section 7. The propagation method is inherited; the 47 instances and the resolution of 172 and 255 are additions to that record. No literature-wide priority claim is made.
4. Fermat Search factor list, linked in Section 6, read 2026-12-07 JST. Its known factors are input candidates, not unproved assumptions.
5. Live upstream forest-complexity reduction, blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6, used only in FIXED_E.md. Theorem 1 is independent of this reduction and of analytic or S-unit inputs.
