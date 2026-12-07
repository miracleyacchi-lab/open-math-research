# Signed binary sources: an explicit lost-root bound and continuity corrections

2026-12-07 JST. This is a targeted mathematical continuation and audit. The principal positive statement below is an **integrated corollary** of the already proved all-parity signed antichain theorem and the elementary signed factorization. It is not a new proof of bounded-X finiteness, H2, or Erdős #1052. No Lean formalization or kernel check was performed.

## 1. Exact domain

Let a,e be positive integers and P a finite set of distinct primes other than 2 and 5 satisfying

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Ordinary valuation one gives two disjoint complete source forests D2,D5, with intrinsic rows

\[
p+1=2^{h_p}5^{w_p}\prod_{q\text{ child of }p}q,
\qquad h_p\ge1,
\]

and a unique supplier for each ordinary prime. Every ordinary child is strictly smaller than its parent. Define

\[
F(S)=\prod_{p\in S}(1+1/p),\quad
c=v_5(2^a+1),\quad X=c+\sum_{D2}w_p,\quad
Y=\sum_{D5}h_p.
\]

The inherited identities are

\[
(1+2^{-a})F(D2)=T_X=5^X/2^Y,\quad
(1+5^{-e})F(D5)=2/T_X,\quad
Y=\lfloor X\log_2 5\rfloor.
\]

For the antichain input assume **8 does not divide e**, and likewise for the second endpoint. This is a literal H2 assumption. It does not require odd e. The exact target retains e>=41, and includes even e. Here a is the exponent of 2 in the candidate integer; v2(a) is its separate dyadic valuation.

## 2. A recovered prior theorem which narrows the residual case

The complete original `signed-all-parity-20261205/PROOF.md`, Git blob
`35caa8713d1e1ad361ee3d129b6e93d2057c7317`, was fetched and read.
Its Section 4 already proves:

> For two balances in the preceding domain, if the old a>=6, the destination a'=2t with t odd and t>=13, and X'=X, then D2 cannot be a proper subset of D2'. No equality of the direct charges c,c' is assumed.

Thus, at fixed X, the forests of distinct exponents

\[
a\ge26,\qquad a\equiv2\pmod4
\]

already form an antichain for **both admitted parities of e**.

The original proof is elementary for this conclusion. It obtains positive charge in each signed half from the opposite-source bound T<313/160 and the forced pure-minus-half contradiction. In a hypothetical inclusion, every new vertex exceeds 2^a. The close signed destination cases are excluded by the two source factors and the new-row charge budgets. At a farther destination, the old components partition between the two new signed halves; their positive odd integers J_+,J_- satisfy J_+J_-=2^a+1 and d_++d_-=a, while each J_i/2^{d_i} lies within 2^{-a/2} of 1. One d_i<=a/2 contradicts its odd/even rational grid. The separate Matveev/no-carry theorem in that paper is **not required for its inclusion obstruction**.

The older `support-antichain-20261204/PROOF.md`, blob
`8e9af005b6cfb4d0af46c1373075769100280f10`, proves the odd-e predecessor. The newer all-parity original must be retained in any current residual classification.

The complete `approximate-overlap-20261206/PROOF.md`, blob
`0842e235abbfbf181174d7ccf72300515b3e108d`, was also read. It already excludes every divergent fixed-X signed family satisfying the square-root approximate-inclusion condition, for both e parities. Its final conditional residuals are fixed b=1 or b>=8 with a=bq, q an odd prime, or a divergent pure dyadic family. Its conclusion is conditional on approximate inclusion; it does not settle arbitrary incomparable signed families.

Accordingly, a statement such as “general even-a fixed-X inclusion chains remain” needs the qualification that the signed b=2 branch has already been excluded. High dyadic b>=8 and arbitrary nonnested families are distinct remaining cases.

## 3. Every signed-source vertex has a square-root bound

Write a=2s with s odd and put

\[
A_\pm(a)=2^s\pm2^{(s+1)/2}+1,\qquad
R(a)=A_+(a).
\]

Direct multiplication gives

\[
A_+(a)A_-(a)=2^a+1. \tag{1}
\]

Both factors are odd and their difference is a power of 2, so they are coprime. Consequently every ordinary binary source root divides one of the two factors, and is at most R(a). Every descendant is smaller than its root. Hence

\[
\boxed{\max D2\le R(a)
=2^{a/2}+2^{(a+2)/4}+1.} \tag{2}
\]

If D2 is empty, the statement is read as a bound on every member. The root/descendant bound itself needs neither fixed X nor a full balance beyond source admissibility; the source factorization suffices. For a>=6,

\[
R(a)<2\,2^{a/2},\qquad
\frac{2^{a/2}}{R(a)}
=\frac1{1+2^{-(a-2)/4}+2^{-a/2}}
\longrightarrow1. \tag{3}
\]

There is no assertion that (2) holds on a=0 mod4, or on odd a.

## 4. Explicit true-root loss at equal transfer

**Corollary 1.** Suppose two exact balances satisfy 8 not dividing e,e', equal transfer X'=X, distinct binary exponents a,a'>=26, and both a and a' congruent to 2 modulo 4. Then there exists a true old binary source root p such that

\[
p\notin D2',\qquad p\le R(a).
\]

In particular

\[
\boxed{F(D2\setminus D2')-1\ge\frac1{R(a)}.} \tag{4}
\]

The same conclusion holds after interchanging the endpoints, with R(a') in the denominator. No exponent-ratio, leaf, depth, root-count or total-charge bound is used.

**Proof.** If every true old binary root were in D2', its complete intrinsic descendant closure would also be in D2'. Thus D2 would be a subset of D2'. Equal forests and equal X force equal a by a=Y+sum_D2 h, contrary to the hypothesis. Proper containment is excluded by the inherited all-parity theorem. Some true root is therefore missing. Its bound is (2), and its own abundance factor gives (4). QED.

This corollary explicitly locates a missing **true source root**, with a numerical bound asymptotic to 2^{a/2}. The older general packet-overlap method instead supplies a bound of order O_K(a 2^{a/2}) for some missing vertex in more general branches. The signed result here uses the stronger existing antichain theorem and is recorded as a direct integration, not as a separate new analytic method or priority claim.

### Coloured and genuine loss must be distinguished

In (4), p is absent from the NEW BINARY forest. If e changes, p might be retained in the new FIVE forest. The assertion is then coloured loss, not necessarily genuine deletion from P.

If e'=e, the entire five forest is fixed by the intrinsic closure of 5^e+1, and X,Y are fixed as well. An old binary prime cannot move into that fixed five forest. Therefore in the common-e case the root in Corollary 1 is genuinely absent from P', and

\[
\boxed{F(P\setminus P')-1\ge1/R(a).} \tag{5}
\]

Equation (5) does not require full support inclusion or an approximate-inclusion hypothesis.

## 5. A quantitative uncoloured obstruction for a bounded-X sequence

Consider any sequence of exact balances with

\[
a_j\to\infty,\quad a_j\equiv2\pmod4,\quad
8\nmid e_j,\quad X_j\le K
\]

for a fixed finite K. Define genuine uncoloured late loss

\[
L_j=\limsup_{k\to\infty}\bigl(F(P_j\setminus P_k)-1\bigr).
\]

**Corollary 2.** Every such sequence satisfies

\[
\boxed{\liminf_{j\to\infty}2^{a_j/2}L_j\ge1.} \tag{6}
\]

**Proof.** The inherited five-source bound

\[
e\le5^X\bigl(X+\lfloor\log_5(3X)\rfloor\bigr)
\]

makes the set of possible e_j finite. Delete the finite initial occurrences of those e values which occur only finitely often. For every remaining j there are arbitrarily late k with e_k=e_j. Since a_k tends to infinity, these k eventually have a_k distinct from a_j. Their five forests and transfers agree. Equation (5) gives L_j>=1/R(a_j). Taking (3) proves (6). QED.

The proof handles varying e_j: it uses an infinitely recurring same-e subsequence for each fixed old index. It does not wrongly infer that all comparisons have no switches.

Thus an alleged bounded-X signed family cannot satisfy
2^{a_j/2}L_j -> 0 even for genuine uncoloured loss. This is a quantitative consequence and a correction to the list of remaining conditional branches. The nonexistence of coloured-AI signed families was already proved in the approximate-overlap report; (6) is not presented as a new general finiteness theorem. No argument here proves that arbitrary hypothetical exact solutions must have small L_j. They can fail the required small-loss premise by the amount explicitly forced in (6).

## 6. Why the odd-a direct-charge theorem does not extend unchanged

The distinction between a root whose **own row** has positive w and a root whose **whole descendant tree** has positive charge is essential.

For the actual ordinary-admissible binary source a=22,

\[
2^{22}+1=5\cdot397\cdot2113.
\]

Its full ordinary rows are

\[
397+1=2\cdot199,\quad199+1=2^3 5^2,
\]

\[
2113+1=2\cdot7\cdot151,\quad
151+1=2^3\cdot19,\quad
19+1=2^2\cdot5,\quad7+1=2^3.
\]

All supplies are distinct and all listed vertices are prime. The two TRUE roots 397,2113 both have w=0. The positive charged rows are 199,19, and the direct source charge is c=1, giving X=4. The source is 3-free. Thus a general theorem forcing a directly positively charged root at an admissible even binary source is false. This is a verified source counterexample, **not** an exact E or H2 example; no compatible five-source completion is claimed.

Another pair of complete components illustrates the ancestry issue. The component rooted at 37 has the sole charged label 19 and ord_37(2)=36. The complete component

\[
622477+1=2\cdot19\cdot16381,\quad
16381+1=2\cdot8191,\quad
8191+1=2^{13},\quad19+1=2^2\cdot5
\]

also has the sole charged label 19, while ord_622477(2)=622476. Both roots themselves have w=0. Thus one cannot replace “root with a charged descendant tree” by “positively charged vertex” in the elementary order inequality ord_p(2)/2<=(p-1)/2: they are different p. In the latter component the root half-order is 311238, despite the only charged vertex being 19.

The roots divide the corresponding plus-power sources by their verified even orders. Their full binary source closures at those exponents were **not** checked, and no full E extension is claimed. Two finite components do not prove an unbounded family with a fixed charged label; they expose the invalid local inference only.

## 7. Correct remaining cases

| Regime | Correct status from the audited originals |
|---|---|
| Fixed X, a=2 mod4, a>=26, actual binary support inclusion | Already excluded by signed-all-parity, both e parities. |
| Bounded X, signed a tending to infinity, coloured square-root AI | Already excluded by approximate-overlap; (6) supplies an explicit genuine-loss quantitative corollary. |
| Bounded X, signed a tending to infinity, arbitrary incomparable supports | Open; (4)-(6) force losses but do not prevent such losses. |
| Bounded X, odd-a support chains | Closed by the later direct-root-charge theorem; this is a different parity of a, not odd e. |
| Bounded X, even a with high dyadic part, unrestricted genuine overlap | Not closed by these deductions. |
| All H2 with unbounded X | Not closed; none of these results supplies a global X cap. |

The exact H2 includes both e parities and is not identical to the original Erdős finiteness problem. No missing sibling branch or global bound is presumed solved.

## 8. Verification and source audit

The companion `even_source_checks.py` uses only exact integers, fractions and deterministic trial division. It checks the signed factorizations and coprimality, the exact root-bound inequalities, the complete admissible source a=22, the two fixed-charge components and their multiplicative orders, and the proper distinction between source and full balance. Its finite range tests are controls of displayed identities, not proofs of universal finiteness or existence of any H2 solution. There are **zero** genuine E/H2 comparison controls satisfying the large signed antichain hypotheses.

Complete primary texts read in this subtask:

- [All-parity signed theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/bba01ffff442c5f118bf746a01e0531b264dc5bb/Erdos1052/Reports/signed-all-parity-20261205/PROOF.md), blob `35caa8713d1e1ad361ee3d129b6e93d2057c7317`.
- [Odd-e antichain predecessor](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/support-antichain-20261204/PROOF.md), immutable blob `8e9af005b6cfb4d0af46c1373075769100280f10`.
- [Approximate-overlap](https://github.com/miracleyacchi-lab/open-math-research/blob/bc848ccf8facebe8a627bcf0bd055eb7784972f9/Erdos1052/Reports/approximate-overlap-20261206/PROOF.md), blob `0842e235abbfbf181174d7ccf72300515b3e108d`.
- [Close inclusion](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/close-inclusion-20261205/PROOF.md), immutable blob `f5ae1c1a39c56ceb4ead9546f5f5d33cbf9396ff`.
- [Charged-order reduction](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/charged-order-quadratic-20261205/PROOF.md), immutable blob `d1078203b3ba69b27e8f7e42204b5361d77cb6a5`.
- [Zero-charge quotient](https://github.com/miracleyacchi-lab/open-math-research/blob/cfb13a6736fcb84e78910593e96aa79109a06ba4/Erdos1052/Reports/zero-charge-quotient-rigidity-20261207/PROOF.md), blob `1688297e2e37cb7c242ff30cb8b10e3c79ff975f`.
- [Signed charge cores](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/signed-charge-cores-20261204/PROOF.md), immutable blob `401c64b533396744af226521780a36efbc7d22c3`.
- The exact local saved direct-root-charge and all-exponent-41 corollary originals were used to check parity and charge terminology.

Only targeted relevant original proofs and ledger entries were read; this is not an archive-wide reproof or an exhaustive world-literature audit. No remote file was changed by this reviewer.
