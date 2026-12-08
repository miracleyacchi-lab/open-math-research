# Exact order lifting for actual side denominators

2026-12-08 JST. Status: M (elementary paper proof), C (finite arithmetic regression), O (unrestricted fixed-e finiteness, both structural children, and the original H2 remain open).

## 1. Target, review scope, and relation to previous work

The fixed starting main was 3f525f1112b09c2fe420fdcbd9555ba3b18992f8. Its Erdős1052 ledger blob was e27e5b673635220608b71fb1adc6acdb79488f75. The exact target is the original
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2,
recorded in ../h2-further-proof-20261207/TARGET_H2.txt. All its hypotheses, including both parities of e, remain unchanged.

Its domain has n=2^a 5^e prod(P), a>=1, e>=41, distinct ordinary primes P outside {2,5}, all original exponent filters, and 8 not dividing e. The assumption on odd e is an implication, not an assumption that e is odd. The target is one uniform bound on a.

The broader exact balance used below is

(E)  (2^a+1)(5^e+1) prod_(p in P)(p+1)
     = 2^(a+1) 5^e prod_(p in P)p.

Ordinary prime supply is unique. It gives two disjoint complete forests, with rows

p+1 = 2^h_p 5^w_p prod_(q in children(p)) q.

A leaf has no ordinary children. An internal exception has at least one child and smooth multiplier 2^h_p 5^w_p different from 2. PR #169273 was freshly read as merged, at 2d4d65e7a174a7b5b4c91becba28b861bb367b9c (2026-12-05 00:05:04 UTC). It reduces H2 to a uniform total leaf bound and a uniform internal-exception bound at each fixed leaf cap. Its accepted conditional exponent bound is not a proof of either child.

Review covered the 250 section headings of the starting ledger, the historical index and a 3,176-file Erdős1052 inventory, then the relevant proofs and failure analyses. This is continuity/source coverage, not an independent reproof of every archived file or all worldwide literature.

The following earlier results were explicitly retained:

- ../fixed-e-compressed-cone-20261208/PROOF.md: a <= 3e+(2m+3e+3)(2m)^(m+1), where m counts marked leaves, branches and non-unit unary rows. Arbitrarily long multiplier-two segments are already allowed; m remains unbounded.
- ../fixed-e-joint-valuation-20261208/PROOF.md and ../branched-return-projection-20261208/PROOF.md: joint periodic valuation constraints and arbitrary branched return bounds already exist. No arbitrary aperiodic complexity cap follows.
- ../source-completion-review-20261207/FIXED_E.md: bounded optimal intermediate defect is equivalent to fixed-e finiteness; it is not an established substitute for that goal.
- ../odd-packet-charge-five-20261208/PROOF.md: odd-a squarefree packets with least exponent prime >=2^55 require charge >=6. General arbitrary-charge termination is not proved.
- ../signed-binary-runs-20261208/PROOF.md: signed expansion bounds are conditional on complexity control; multiple prime rays and unrestricted pure leaves remain.
- ../translation-wieferich-20261208/PROOF.md: a pure primitive period without a translation witness has a Wieferich prime in its reduced fixed-point denominator. This alternative is prior work.
- ../side-denominator-translation-20261208/PROOF.md: an explicit high-dyadic cap under the hypothesis that all actual side primes are non-Wieferich.
- ../signed-greedy-fork-20261208/PROOF.md: absolute virtual costs, arbitrary-arity greedy obstruction and cleared-numerator lower bounds.
- Concurrent update ../phase-return-gaps-20261208/PROOF.md (blob ab58a2aadcdba42eb6cc3802c367827e256f0257) was read before publication. It also uses the exact saturated-prime translation test and the bound (q-1)ord_B(2) for terminal source rays, alongside a phase-zero prime-return bound. Those ingredients are shared prior/concurrent work, not separately claimed as discoveries here. It retains unbounded cofactor/other-ray-height conditions.

The refinement here is the equivalent denominator-order test, its use on every actually visited denominator to replace the blanket non-Wieferich hypothesis in the earlier cap, and the increasing order-supplier chains in the stable alternative. The explicit fixed-side warning below clarifies the remaining obstruction. No priority beyond the inspected archive is asserted.

## 2. Exact arithmetic criterion

For odd B>1, let

s(B)=ord_B(2),  rad(B)=prod_(q prime, q|B) q,

S(B)={q prime : q|B and ord_(Bq)(2)=q s(B)}.

For every q|B,

(1)  q in S(B)  iff  v_q(2^s-1)=v_q(B).

To prove this, put v=v_q(B) and E=2^s-1. Since B|E, v_q(E)>=v. If the inequality is strict, Bq already divides E and ord_(Bq)(2)=s. Otherwise, odd-prime LTE gives v_q(2^(s q)-1)=v+1. An exponent giving 1 modulo Bq must be a multiple ms of s, and LTE requires q|m. Thus the new order is exactly qs. This also proves that these are the only two possible orders.

Consequently,

(2)  S(B) is empty
     iff B rad(B) divides 2^s-1
     iff ord_(B rad(B))(2)=ord_B(2).

Call this equality "stable order" in this note. It is a computable arithmetic property, not a conjecture or an assertion of prime-forest admissibility.

## 3. Positive rational cycles and the exact stopping test

Let 0<A<B, with A and B odd and gcd(A,B)=1. The pure rational update is

h=v_2(A+B),  A -> (A+B)/2^h.

Its values remain odd, positive, below B and coprime to B. The update is the first return to odd representatives of multiplication by 2^(-1) modulo B. The latter orbit has length s=ord_B(2), so the first-return cycle has total binary height exactly s.

If h_0,...,h_(ell-1) are its heights, set H_j=sum_(i<j) h_i. One complete cycle gives the integer

C=sum_(j=0)^(ell-1) 2^H_j = (2^s-1)A/B.

For an actual descending pure path with these heights,

p_j+1=2^h_j p_(j+1),

the exact endpoint identity is

(3)  p_start=2^s p_end-C.

For q|B this becomes p_end=p_start+C modulo q. Since gcd(A,B)=1, (1) gives

(4)  C is nonzero modulo q iff q in S(B).

Suppose every prime dividing B is forbidden as a path label, including the initial label. This holds for actual side primes, the excluded distinguished prime 5, and the separately supplied 3 in the application below. The virtual terminal label 1 is also nonzero modulo these primes.

If q in S(B), then q consecutive cycle endpoints run through every residue modulo q. One would be divisible by q and cannot be an allowed prime label. Therefore q-1 complete cycles are impossible. At most q-2 complete cycles and one proper partial cycle can occur:

(5)  H_pure < (q-1)s.

This is valid while sufficient binary precision determines the actual heights by the rational state, or for a known exact repeated word. It is not a statement about arbitrary signed states or arbitrary prime paths.

There is a useful sharper parity case. If v_3(B)=1 and 3 does not divide s, the cycle must contain an even height. Otherwise s even implies an even number of odd heights, and C=sum 2^H_j is divisible by 3 by alternation. But v_3(2^s-1)=1, v_3(B)=1 and 3 not dividing A imply 3 not dividing C. Thus a path on which every pure height is odd has H_pure<s in this case.

The stable alternative is exact for prime-modulus translations: any prime q dividing 2^s-1 but not B already divides C. Therefore

(6)  S(B) is empty iff rad(2^s-1) divides C.

No other prime divisor of the cycle multiplier supplies a missed nonzero translation when (2) holds. This does not mean a stable cycle is realized by genuine prime labels.

## 4. Structure of an actual stable denominator

In the high-dyadic setting, an actual reduced denominator has the form

B=3*5^b*J_B,

where b>=0 and J_B is squarefree with prime factors >5, all congruent to 1 modulo 3. They are distinct actual side labels, disjoint from the selected path, and no such label is introduced twice. **Correction (2026-12-08):** in this positive recurrence an already retained denominator factor cannot cancel; only a newly introduced factor can cancel immediately. Indeed C=(A+B)/2^h is coprime to B, so B_next=B D/gcd(C,D) is a multiple of B. The earlier sentence allowing previously retained factors to disappear was inaccurate. The upper bounds below remain valid. See [the continuation proof](../denominator-persistence-return-20261208/PROOF.md) for the stronger invariant and its scope. In particular v_3(B)=1.

Suppose S(B) is empty. Then:

(a) J_B is nonempty. If J_B=1, s is 2 when b=0 and 4*5^(b-1) otherwise. Hence 3 does not divide s and 3 belongs to S(B), a contradiction.

(b) Some side prime r has 3|ord_r(2). Stability at 3 gives v_3(2^s-1)>=2, hence 3|s. Neither ord_3(2)=2 nor ord_(5^b)(2) supplies this factor.

(c) If b>0, some side prime r has 5^b|ord_r(2). Indeed stability gives v_5(2^s-1)>=b+1 and thus v_5(s)>=b. The order modulo 5^b supplies only 5^(b-1), so the extra factor must come from a side order. Because r=1 modulo 3 and r is odd,

(7)  r >= 6*5^b+1.

(d) Every non-Wieferich side prime q has a larger side prime r with q|ord_r(2). Here base-2 Wieferich means 2^(q-1)=1 modulo q^2. If q is not Wieferich, then v_q(2^ord_q(2)-1)=1. Stability and squarefreeness of J_B force q|s by LTE. This cannot be supplied by the orders modulo 3 or 5^b, or by ord_q(2), which divides q-1. Hence it is supplied by ord_r(2) for another side prime r>q. Since r=1 modulo 3,

(8)  r >= 6q+1.

Following such increasing edges in the finite side set ends at a Wieferich side prime. In particular the largest prime of J_B is Wieferich. A chain of t edges from q to a terminal prime W satisfies

(9)  W >= 6^t q+(6^t-1)/5.

If b>0, a terminal Wieferich prime is therefore at least 6*5^b+1. The witnesses in (b) and (c) need not be the same prime.

These are necessary conditions. They do not prove that any stable denominator is possible inside E, or that none is possible.

## 5. Refinement of the previous high-dyadic source bound

Assume E and a=2^k u, u odd, k>=3. Put T=k+1. Unique supply and the existing root-order argument give a unique binary source root r_0 that directly supplies 3, with r_0=1 modulo 2^(k+2) and h_(r_0)=1. Every other ordinary label except 3 is 1 modulo 3; at its 3-free row h+w is odd.

Choose any path below r_0 through a child different from 3. At the root let J_* be the product of other children, excluding 3. At each later path row let J_i be the product of all children other than the selected child; the terminal virtual child is 1. Let

J=J_* prod_i J_i,
K >= w_(r_0)+sum_i w_i,
Q=max prime factor of J, or 1 if J=1,
M=J5^K,
r=K+omega(J),
L=ceil(log_2(6M)).

The roots represented in J are distinct by unique supply. No bound on these parameters is assumed.

The positive rational state starts at 1/(3*5^w_root*J_*). Whenever the remaining precision t is greater than v_2(A+B), its update is the reduced form of

(A+B)/(2^h 5^w J_i B).

It remains in (0,1). Its denominator divides 3 times the product P of all positive multipliers 5^w J_i accumulated so far, with P<=M. Therefore B<=3P and h<=L. Each positive event increases P by a factor at least 5; there are at most r such events.

**Refined theorem.** If every actual denominator encountered during pure runs has S(B) nonempty, then

(10)  k+1 <= 4QJ5^K
             +(K+omega(J)+1) ceil(log_2(6J5^K)).

The earlier theorem assumed that every side prime was non-Wieferich. The present hypothesis only asks for a translation witness at the denominators actually visited; some side primes may be Wieferich.

Proof. For J>1, Q>=7 bounds every denominator prime, including 3 and 5. By (5), each pure run has height <QB<=3QP. If J=1, the preceding parity argument for B=3*5^b gives height <s<=B=QB, preserving the constant in (10). Distinct pure runs have accumulated products growing by factors at least 5, so their P-values sum to at most 5M/4. Their total height is <15QM/4<4QM. The at most r positive rows each have height <=L.

If T>4QM+(r+1)L, the processed height bound keeps remaining precision >L. An actual height at least that remaining precision would force 2^t|A+B, impossible since v_2(A+B)<=L. Thus the rational updates stay valid until the terminal virtual label 1. At that point 2^t divides the nonzero B-A, although 0<B-A<3M<2^t. This is a contradiction.

The case where r_0 has no child other than 3 satisfies 2^T | (3*5^w_root-1), directly giving a smaller bound.

Equivalently, without the witness hypothesis:

**Either (10) holds, or before binary precision fails the actual path encounters a denominator B with stable order (2).**

That denominator divides 3J5^K, has v_3(B)=1, and must satisfy all the conditions in section 4. This is the precise residual of this method. It is not an unconditional upper bound on k, since J and K can grow and stable denominators have not been excluded.

## 6. Why virtual signed costs cannot be charged to local size alone

For any fixed odd J>1 coprime to 5, suppose

J=epsilon*5^z modulo 2^t, epsilon in {+1,-1}, z an integer.

Then

(11)  2^t <= (J+1)5^|z|,

hence |z| >= (t-log_2(J+1))/log_2(5).

For z>=0 use J-epsilon*5^z; for z<0 use J5^(-z)-epsilon. Each is a nonzero integer divisible by 2^t, with absolute value at most the right side. Nonzero follows from J>1 and gcd(J,5)=1. The conclusion includes the minimum-absolute signed representative.

In particular the genuine closed local tree {7} has H=3,W=0 and one vertex, but its signed logarithms satisfy |z| >= (t-3)/log_2(5). Their increasing size need not represent increasing local tree size or charge.

This is an explicit application of the previous cleared-numerator mechanism, not a new finiteness theorem. It does not construct exact solutions E with this subtree at arbitrarily high precision. Any bound invoking complete source compatibility would require an additional global argument.

A separate attempted charge induction also fails: ordinary real convergence does not preserve a 5-adic numerator. The earlier control R_n=(2^(20n+2)+1)/5 gives

2^(20n)/R_n = 5/(4+2^(-20n)) -> 5/4,

while each finite term has five-valuation zero and the limit has valuation one. These are not prime-forest solutions. They show why removing a charged root alone cannot establish an arbitrary-charge gap.

## 7. Checks, examples and limits

check.py uses totient-factor order reduction, exact integer valuations, and one representative of each rational cycle. independent.py uses successive modular powers, a separately implemented rational update, and all tested odd coprime numerators. Both are standard-library Python. Verification counts, source hashes and output hashes are in verification.json.

Representative denominator controls:

| B | ord_B(2) | S(B) |
|---|---:|---|
| 3*1093 | 364 | {3} |
| 3*3511 | 3510 | empty |
| 3*7*1093 | 1092 | empty |
| 3*5*3511 | 7020 | empty |
| 3*25*3511 | 7020 | {5} |

Thus a Wieferich factor does not alone prevent the refined translation argument. Stable order is also an algebraically real alternative. These fixtures are not admissible E forests: the previous forced closures of 1093 and 3511 already collide with the unique supply of 3 in the high-dyadic setting.

No general exponent, forest-size, prime-size or period cutoff enters the proof. Finite tests check arithmetic and edge cases; they do not prove the universal statements. No Lean kernel run or official checker submission is claimed for this report.

Unresolved: arbitrary growing side products, exact prime realization/completion of stable denominators, the odd part u, odd a, general fixed-e finiteness, uniform leaf/exception bounds, and H2 itself. The original problem has not been solved or assigned a numerical completion percentage.

## 8. Primary sources and historical attribution

- [Subbarao-Warren (1966), Unitary Perfect Numbers](https://doi.org/10.4153/CMB-1966-018-4): the original PDF was re-read, including fixed-v2 and fixed-prime-count finiteness. Neither statement is fixed-v5 finiteness.
- [Graham (1989), Unitary Perfect Numbers with Squarefree Odd Part](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf): the original theorem and path construction were re-read. Its squarefree odd part excludes the present 5^e, e>=41.
- [Maciejewski, arXiv:2605.20475v2](https://arxiv.org/html/2605.20475v2): primary text was re-read. It expressly does not prove finiteness. Its Proposition 1 uses the invalid implication q|p-1 => q|p^e+1 for odd q: the latter expression is 2 modulo q. Its 3-Higgs bridge and downstream global exclusions are not imported. This gap was already noted in the research archive.
- Earlier primary audits of DeBoer (1993), Hargrave, Wall, Hagis and Goto remain in ../source-path-dyadic-valuation-20261206/DEBOER_1993.md, ../source-path-dyadic-valuation-20261206/LITERATURE_AUDIT.md, ../source-completion-review-20261207/LITERATURE.md and ../boolean-cut-cancellation-20261206/LITERATURE_AUDIT.md. DeBoer/Zenodo originals were not newly reacquired successfully in this turn, and this report does not claim they were.
- [Merged reduction PR #169273](https://github.com/lefttosolve2/open-math-agents/pull/169273).
- [Erdős Problems #1052](https://www.erdosproblems.com/1052) and [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean): the global finiteness statement remains listed as open. The solved annotation for evenness is a different theorem.
