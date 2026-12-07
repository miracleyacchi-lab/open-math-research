# Genuine-prime rigidity and the asynchronous two-ray remainder

2026-12-07 JST. Continuation at repository snapshot `1762870128a1b99e1c045990fb5279046d46560a`; Erdős ledger blob `749a137abca7fd3027629119612f050fe489c2ac`.

## Outcome and novelty boundary

No unconditional fixed-X finiteness, prime-forest complexity bound, or proof of H2 was obtained. The work below tests the missing prime-supply step rather than assuming bounded carries or bounded syntax. The main useful output is an exact description of the integer remainder for multiple asynchronously growing prime rays, together with a calculation showing why the direct fixed-linear-form Subspace-Theorem setup does not have the required smallness. These identities clarify an existing obstruction; they are not a new finiteness theorem.

The earlier fixed-context pumping discussion is not the strongest available result. A stronger nested-return obstruction, already proved in `Reports/recurrent-path-obstruction-20261204/PROOF.md`, was recovered and checked in full. It handles changing contexts and arbitrary branching, but still does not bound the complexity of every actual source forest. This inherited theorem must not be counted as a discovery of this continuation.

All claims below retain genuine distinct ordinary primes and unique ordinary supply when those hypotheses are stated. No composite-label construction is asserted to be an H2 solution. The exact assigned H2, both e parities and every original exponent filter remain unchanged.

## 1. Prior sources read and compared

Complete main texts used in this continuation:

- `Reports/source-completion-review-20261207/GRAMMAR.md`.
- `Reports/prime-reuse-ray-20261206/PROOF.md`.
- `Reports/recurrent-path-obstruction-20261204/PROOF.md`.
- `Reports/periodic-path-compression-20261206/PROOF.md`.
- `Reports/unit-signature-20261206/PROOF.md`.
- `Reports/correlated-rays-20261205/PROOF.md`.
- `Reports/weighted-monomial-relations-20261207/PROOF.md`.
- `Reports/two-path-witness-20261205/PROOF.md`.
- `Reports/multi-root-slack-20261206/PROOF.md`.
- `Reports/nested-ray-monomial-20261206/PROOF.md`.
- `Reports/shared-frontier-ray-gap-20261205/PROOF.md`.
- `Reports/nested-band-packing-20261207/PREFIX_GAP.md`.
- `Reports/single-path-block-20261206/PROOF.md`.
- `Reports/support-cuts-20261204/SINGLE_WORD.md` and `UNARY_PATH.md`.

Targeted searches also recovered the pre-existing mod-5 phase automaton in `Research/2026-12-01/modular-scc/README.md`, the adaptive exponent representatives and the mod-15 path potential. The phase transitions 1→1, 1→2, 2→3, 3→3 on a pure unary tail are already known. They restrict exponents modulo four but do not bound their exact values. This is not an exhaustive reproof of the archive, and external analytic theorems were not freshly formalized or independently reproved here.

## 2. What unique prime supply really gives for changing contexts

On any genuine ascending ancestor path

    p_0 < p_1 < ...,
    p_i = m_i p_(i-1) - 1,

the effective multiplier m_i includes powers of 2, powers of 5 and any off-path ordinary child primes. Every ordinary prime in these off-path factors can occur in only one such row. In particular the initial prime p_0 is coprime to every m_i: at the first row squarefree ordinary supply removes it from the cofactor; at later rows it has already been supplied once. Hence every affine map x→m_i x−1 is invertible modulo p_0. This is valid without a bound on branching or on the multiplier alphabet.

Invertibility alone does not make the changing sequence periodic. The stronger inherited nested-return theorem applies as follows. Write F_t for the composition of the first t affine maps modulo p=p_0. If offsets r_j satisfy

    S_0=0, S_j=S_(j-1)+r_j,
    m_(r_j+i)=m_i mod p for 1<=i<=S_(j-1),

then all subset sums of the r_j are represented by corresponding ordered compositions. With p such returns, two of the p+1 values F_(S_j)(0) agree. Cancelling the invertible common prefix gives F_t(0)=0 at a positive index, hence p divides a later larger prime, a contradiction.

Thus every infinite actual ancestor word has, at each starting vertex, some finite prefix that never appears again later modulo that starting prime. The archived theorem further proves that its exact factor complexity c(n) satisfies c(n)−n→∞. The conclusion is a necessary nonrecurrence condition, not nonexistence of every infinite word. Variable words with arbitrarily complicated private prefixes are not excluded. No implication from bounded five charge to recurrent prefix structure was obtained.

## 3. Exact multiple-ray model and its hypotheses

Use the inherited restricted reduction: a hypothetical strictly nested sequence of complete binary source forests at fixed X and bounded leaves. After a finite stage the leaves, branching vertices, positive-five-charge rows and direct five charge are stationary. All remaining changes are pure unary extensions on r growing paths. The existence of such a nested bounded-leaf reduction is NOT proved for arbitrary H2 families.

Absorb stationary roots and the direct five factor into a fixed positive odd integer C. Let b_i be the fixed anchor on ray i. At a current prefix define

    p_i = current prime on ray i,
    H_i = cumulative added binary exponent,
    x_i = p_i / 2^H_i,
    S = sum H_i.

Each genuine pure edge is p_i→2^h p_i−1, h>=1. Its normalized coordinate subtracts 2^(-H_i,new). Thus x_i decreases to a positive alpha_i and

    0 < delta_i := p_i − 2^H_i alpha_i <= 1.

The endpoint source identities are

    C product p_i = 2^(a_*+S)+1,
    product alpha_i = 2^a_*/C.

For an infinite genuine prime path the upper bound delta_i=1 cannot occur: equality would require every subsequent h to equal 1, giving a periodic affine tail and prime reuse. Hence 0<delta_i<1 in this setting. No synchronization of the H_i or of the update schedule is assumed.

## 4. The exact integer remainder and the dimension obstruction

At EVERY asynchronous prefix of these same infinite paths, define

    D = C product p_i − 2^(a_*+S).

The rational limiting product makes this a positive odd integer. Substituting alpha_i=(p_i−delta_i)/2^H_i gives the exact formula

    D = C [ product p_i − product(p_i−delta_i) ].       (R1)

Consequently

    0 < D < C [ product p_i − product(p_i−1) ],        (R2)
    gcd(D, C product p_i)=1.                          (R3)

For (R3), reduction modulo any odd prime divisor of C product p_i leaves the negative power of 2. No cancellation of ordinary prime multiplicities has been assumed; their coprimality is explicit.

If only ray i is updated by p_i'=2^h p_i−1, then

    D' = 2^h D − C product_(k!=i) p_k.                (R4)

This follows by expanding the new product and the new power of 2. It is the full-source analogue of the one-path integer-remainder recurrence.

For one ray, (R2) becomes 0<D<C. The finite integer interval is independent of the current prime. In the pure dyadic case the inverse step is also unique: from D' the predecessor D is the odd part of D'+C and h its exact dyadic valuation. The finite-state/prime-reuse mechanism therefore applies.

For two rays, write the current primes as p,q. The formulas become

    D = C(p delta_q + q delta_p − delta_p delta_q),
    0<D<C(p+q−1),
    update p: D' = 2^h D−Cq,
    update q: D' = 2^k D−Cp.                          (R5)

The competing frontier prime is now an indispensable part of the reverse state. For a fixed q, D'+Cq still determines the odd predecessor D, but q itself changes along the other ray and is unbounded in this hypothetical regime. The original prime endpoint condition gives D=1 at every completed source, while (R5) permits large intermediate values. No bound independent of p,q follows from (R2) or (R3).

For r rays the upper bound in (R2) has degree r−1 in the current frontier primes. The missing finite-state step is therefore already visible at r=2; replacing it by the one-ray constant bound discards precisely the competing-prime factors.

These formulas do not assert that an infinite actual family exists. They state what its exact arithmetic would have to satisfy. A uniform bound on the maximum D along a suitable order would return to the inherited bounded-defect termination theorem and the fixed-e equivalence from the previous report, rather than remove the missing condition.

## 5. Why a rational full product does not force an algebraic component

The exact endpoints give

    product x_i = (2^a_*/C)(1+2^(-a_*-S)).

For any proper nonempty subset I,

    0 < x_I−alpha_I <= alpha_I 2^(-a_*-S),
    denominator(x_I) = 2^(sum_(i in I) H_i).

The archived nested-ray theorem uses the complementary subset with total height at most S/2 on an infinite subsequence and Ridout's theorem to show that every nonempty proper alpha_I is transcendental. This is inherited, not newly proved by a fresh external theorem invocation here.

Even the rational case is excluded elementarily. If alpha_I=u/v is rational, clearing the dyadic denominator gives a positive integer bounded above by a fixed constant times 2^(-sum_(i notin I)H_i), impossible as all growing rays diverge. In particular for two rays the hypotheses force both alpha and beta to be irrational; with the archived Ridout input they are both transcendental, while alpha beta remains the fixed rational 2^a_*/C.

A rational product of two transcendental real numbers does not contradict any field property. The source equation does not make either factor algebraic. Finite total five charge fixes the powers of 5 occurring in the model but does not change this inference.

## 6. The direct Subspace-Theorem height test fails at the other frontier

For two rays the natural primitive integer vector is

    z=(2^(H+K), p 2^K, pq).

Its height is comparable to 2^(H+K), because p/2^H and q/2^K stay in fixed positive compact intervals. At completed source endpoints the fixed rational linear form

    L_1(z)=C z_3−2^a_* z_1

equals 1 exactly. Take the other two real linear forms to be z_1,z_2, and the coordinate forms at the dyadic place. Then the product of the three real absolute values is comparable to 2^(2H+2K), while

    |z_1 z_2 z_3|_2 = 2^(-H-2K),

because p,q are odd. Their combined product is therefore comparable to 2^H, not a negative power of the height. Swapping the roles of p,q leaves the analogous factor 2^K. Both diverge.

This is an exact failed-smallness calculation for this particular natural linear-form setup, not a proof that no conceivable Subspace-Theorem argument can work. Using a form involving alpha or beta would require those coefficients to be algebraic; the inherited result says they are transcendental. Treating pq as an S-unit enlarges S by the moving endpoint primes, so it does not supply a fixed-rank equation either.

Thus neither the direct denominator separation nor this fixed rational linear-form argument supplies a bounded invariant for two asynchronous rays. A further independent approximation, a new algebraic relation, or a genuinely stronger prime-supply constraint would be required.

## 7. Extension-digit limits do not automatically restore rationality

For consecutive source endpoints define

    s_i=2^a (x_i−x_i'),

where a is the earlier full source exponent. Each s_i is a finite sum of distinct shifted binary digits from new vertices on ray i. Existing work proves that every cluster vector satisfies

    sum_i s_i product_(k!=i) alpha_k = 2^a_*/C,

and cannot have all coordinates rational. For two rays at least one coordinate is transcendental by substituting beta=(2^a_*/C)/alpha and using the inherited transcendence of alpha.

The tempting missing assertion would be that bounded five charge forces these digit-sum cluster coordinates to be rational. It does not follow from their being finite binary sums at each finite stage: the number and locations of the digits are unrestricted, and limits can be irrational. The prior shared-frontier theorem already forces arbitrarily many new vertices in suitable fixed windows at the source scale. No argument forcing bounded digit complexity or rational cluster values was found here.

## 8. Final assessment

Unique prime supply proves invertibility of every path context and rules out recurrent prefix structures far more generally than a fixed periodic word. It also makes the current frontier factorization intrinsic. These facts were retained throughout the attempt. They do not make the multiple-ray remainder independent of the other moving frontier primes.

No new universally valid bound closes the two-ray case, let alone unrestricted H2. The concrete unresolved quantity is the degree-(r−1) remainder in (R1)–(R4), or an alternative invariant that simultaneously controls it and preserves every genuine prime-supply relation. Assuming it is bounded would simply reintroduce the known missing condition.

No new Lean execution, formal acceptance, GitHub mutation or numerical H2 witness is claimed. The displayed recurrences and valuation products are exact algebraic derivations; no finite experiment is used as evidence of a universal prime-producing or prime-excluding statement.
