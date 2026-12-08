# Persistent denominators and exact prime-return heights

2026-12-08 JST. M: elementary paper proofs. C: independently implemented finite arithmetic controls. O: the original H2, its two structural children, and unrestricted fixed-e finiteness remain open. No new Lean acceptance is claimed.

## Target and continuation scope

The starting main was 731f28b49fa98c3dbd06af553efe505aa880e76d. The subsequent source-navigation and near-correlated-ray updates through 3cb0f72d82fab51ca6f0def504e2e35760e0d6b3 were read and preserved. The exact target remains

    Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.

The saved declaration in ../h2-further-proof-20261207/TARGET_H2.txt was read again: all exponent filters, e>=41, 8 not dividing e, both parities of e, and the implication for odd e remain unchanged. Its goal is one absolute uniform upper bound on a, not an a bound depending on an unbounded side product.

Use the broader necessary exact balance

    n = 2^a 5^e prod_(p in P)p,
    (2^a+1)(5^e+1) prod_(p in P)(p+1)
       = 2^(a+1)5^e prod_(p in P)p.                       (E)

Here P consists of distinct ordinary primes outside {2,5}. Unique ordinary supply yields disjoint complete prime forests, with rows

    p+1 = 2^h_p 5^w_p prod_(q in children(p))q.

A leaf has no ordinary child. The high-dyadic application in Part I has a=2^k u, u odd, k>=3. The unique binary root supplying 3 is 1 modulo 2^(k+2); every other label except 3 is 1 modulo 3. These source facts and the positive-state construction are inherited, not reproved as new results.

The previous global inventory and literature review were continued with targeted reads of phase-return-gaps, terminal-ray-return, prime-reuse-ray, support-cuts/PATH_PLATEAUS, path-cofactor-quotients, grouped-path-cofactor, fixed-e-joint-valuation, one-leaf-binary-periodic and exact-denominator-order. The concurrent near-correlated-rays-20261208 proof (blob b34887e283b3a0b1d177b06d6d5af8b0f28fae01) was read before publication. It addresses fixed starts and cofactor under a near-correlation hypothesis, which is not forced in general; its p-adic argument is not used as a premise here. This is not an independent reproof of every archived file or an assertion of worldwide priority. The new deductions are the persistent-denominator correction, ordered five-restoration resources and finite terminal-Wieferich support certificate, followed by an exact version of the existing phase-zero return mechanism. Part III applies the previously established Fibonacci word count to narrow the stable-denominator residual; the counting method is explicitly inherited.

## Part I. Persistent actual side denominators

### 1. Setting and correction

Use the earlier positive actual-side recurrence on a path below the unique
high-dyadic binary root supplying 3, throughout one consecutive prefix or
segment in which every update is valid at the remaining binary precision.
Do not join states across a precision failure or restart. Every state is reduced, with
0<A<B, A,B odd, gcd(A,B)=1, v3(B)=1. Every update considered here occurs while
binary precision determines the actual row height. Write

    h=v2(A+B), C=(A+B)/2^h, D=5^w J_i,

where J_i is a squarefree product of newly encountered actual side primes,
all >5 and 1 modulo 3. Side labels are never introduced twice. The update
is the reduced form of C/(BD). Then

    gcd(C,B)=1, g=gcd(C,D), A'=C/g, B'=BD/g.                 (1)

In particular B divides B'. This follows directly from gcd(A+B,B)=1;
division by 2 does not affect any odd divisor of B. Also 0<C<B.

This corrects the earlier sentence in exact-denominator-order-20261208 section 4 (commit 731f28b49fa98c3dbd06af553efe505aa880e76d),
"Reduction may remove previously encountered factors." In this positive
recurrence, a factor already present in the reduced denominator never
cancels. Newly introduced factors can cancel immediately; an actual side
label canceled on arrival never occurs again. Previous bounds using
B | 3J5^K remain valid; the correction strengthens the invariant.

For a newly introduced side prime q, it is retained exactly when q does
not divide C. The product of all canceled new side primes divides C<B.
Let b=v5(B). Equation (1) gives

    b'=b+w                     if b>0,
    b'=max(0,w-v5(C))           if b=0.                     (2)

Thus b is nondecreasing. Once any factor 5 is retained, ALL subsequent
actual five charge is retained. Before that time, cancellation can occur
and must not be suppressed in accounting. A positive root charge is
retained from the initial state 1/(3*5^w_root*J_*).

A concrete locally prime control of early cancellation is the tree

    281921 -> {3,19,2473}, 2473 ->1237 ->619 ->31,

with rows 281922=2*3*19*2473, 2474=2*1237, 1238=2*619,
620=4*5*31, 32=2^5, 20=4*5, and 4=2^2. All seven labels are prime and
distinct, the tree abundance is 409600/281921<2, and the root is 1 mod64.
Following 2473 and regarding 19 as the side root gives the valid precision
prefix

    1/57 --(h1,w0)-->29/57 --(h1,w0)-->43/57
         --(h2,w1)-->5/57.

At the last update C=25 and one actual unit of five charge cancels while
b stays zero. This is a genuine LOCAL prime tree, not a complete E or H2
solution: its root exceeds the Fermat packet 2^16+1 and hence cannot be
the required 3-supplying root at k=4. It only checks the cancellation
caveat and the distinction between local congruence and source completion.

### 2. Persistence of old saturated ordinary factors

Write B=3*5^b*J_B, with J_B the product of retained side primes, and
L(B)=ord_B(2). Equation (1) makes the retained prime set grow monotonically
and L(B) divide L(B'). For any old odd prime q dividing B,

    vq(2^L(B')-1)=vq(2^L(B)-1)+vq(L(B')/L(B)).             (3)

Consequently any already saturated squarefree factor (3 or a side prime)
stays saturated forever: its valuation in B remains one and its valuation
in 2^L-1 never decreases. It cannot become a translation witness again.
The prime 5 is different because its denominator exponent can increase.

This monotonicity is for the positive actual-side recurrence. It is not
asserted for signed virtual recurrences or arbitrary rational deformations.

### 3. Exact stable-to-stable certificate

Set

    U(J)=max_{r|J} v5(ord_r(2)), with U(1)=0.

If b>0, the order modulo 5^b is 4*5^(b-1), so

    v5(L(B))=max(b-1,U(J_B)),
    v5(2^L(B)-1)=1+max(b-1,U(J_B)).                        (4)

Therefore 5 is a translation witness exactly when b>U(J_B); it is
saturated exactly when b<=U(J_B). When b=0 there is no condition at 5.

Suppose B is stable, meaning ord_(B rad B)(2)=ord_B(2), and B' is any
later actual denominator. All old non-five conditions persist by (3).
Then B' is stable IF AND ONLY IF:

  (i) b'=0, or b'<=U(J_B');
  (ii) each newly retained q in J_B' minus J_B is Wieferich to base 2,
       or q divides L(B').

For a non-Wieferich q, putting d=ord_q(2) gives vq(2^d-1)=1 and q not
dividing d. LTE makes vq(2^L(B')-1)=1+vq(L(B')), proving (ii). A Wieferich
q automatically has valuation at least two. These are exact arithmetic
conditions on the growing denominator, not assumptions of prime-forest
completion.

If B' is stable and a newly retained non-Wieferich q is larger than every previously
retained side prime, any supplier r with q|ord_r(2) must itself be new and
larger than q. Following such dependencies among the new large primes
must end at a NEW Wieferich prime. Smaller new primes can instead be
supplied by an old larger side prime, so that qualification is necessary.

With no new retained side prime, U is constant. Once b>U, the prime 5
remains a translation witness at every subsequent state until a side
prime increases U. Formula (2) accounts for any early canceled charges.

### Finite certificate for a fixed retained Wieferich set

Let T be a fixed finite set of retained Wieferich side primes. Construct
C(T) starting with T and recursively adjoining every prime q>5
that divides ord_r(2) for an already included r. Every adjoined q is
strictly smaller than r, so C(T) is finite and computable by exact integer
factorization and modular order calculations. If an actual stable state
has EXACTLY T as its retained Wieferich set, then

    J_B divides product_(q in C(T)) q,
    b<=U(C(T)) when b>0,
    B <= 3*5^U(C(T))*product_(q in C(T)) q.                (5a)

Indeed every retained non-Wieferich prime has an increasing order-supplier
chain ending at a retained Wieferich prime in T. Reversing that chain
places it in C(T). C(T) may contain primes not 1 modulo 3; only the actual
retained subset must meet that congruence. The five condition follows from (4). The case T empty
has no stable state. Candidate denominators can be finitely enumerated
from subsets of C(T) and b=0,...,U(C(T)), then checked by the exact order
test and the specified retained Wieferich set. No numerical prime cutoff
is assumed: this is a theorem for every supplied finite T.

Within the same consecutive valid prefix, since retained factors persist,
if T is the current retained Wieferich
set and a new non-Wieferich q outside C(T) is retained, full stability
cannot recur until a NEW Wieferich side prime is retained. Repetition of
an identical stable denominator and source completion remain unresolved;
(5a) alone is not an exponent bound.

### 4. Distinct restoration witnesses and actual forest mass

Consider the ordered rational states on one consecutive binary-precision-valid
prefix or segment of a finite actual path, without jumping over a precision failure.
Call a state five-good when b>0 and b>U. A five-restoration is a transition
from a five-good state to one with b<=U. Equivalently, it is the first
state with b<=U after a nonempty consecutive run of five-good states.
This definition concerns the five condition; the new state need not be
stable at its other primes.

Let the restoration states have five exponents b_1,...,b_m in time order.
At a restoration, b has not decreased, while previously U<b. Hence U
must strictly increase, through a NEWLY retained side prime r_j satisfying

    5^b_j | ord_(r_j)(2),  r_j >=6*5^b_j+1.               (5)

The factor 6 uses r_j odd and r_j=1 modulo 3, together with 5^b_j|r_j-1.
Between two restorations, a new five-good state is necessary. Since U
never decreases, its b is strictly larger than the preceding restoration
exponent. Thus

    1<=b_1<b_2<...<b_m,                                  (6)

and the witnesses are distinct. In particular sum b_j>=m(m+1)/2.

The actual complete side trees rooted at r_1,...,r_m are disjoint: they
are branches off the same selected path, introduced at different rows.
Let S be their union, H=sum_(v in S)v2(p_v+1), W=sum_(v in S)v5(p_v+1).
Exact forest cancellation gives

    (prod_j r_j) F(S)=2^H5^W,  F(S)=prod_(v in S)(1+1/p_v)>1

when m>=1. Combining with (5) gives, for m>=1, the all-size resource law

    2^H5^W > 6^m5^(sum_j b_j),
    H log_5(2)+W > sum_j b_j + m log_5(6)
                >= m(m+1)/2 + m log_5(6).                (7)

No upper cutoff on side primes, depth, number of leaves, or exponent sizes
is used. If W<=e, (7) also yields a lower bound on actual binary height
H>log_2(5)*(sum b_j-e)+m log_2(6). It does not bound m or k independently
of the actual available resources.

In an exact E forest H<=a and W<=e. Consequently the same valid prefix
satisfies 2^a5^e>6^m5^(m(m+1)/2) for m>=1. This is a necessary lower
resource bound, not an absolute upper bound on either exponent.

There is an additional genuine plus-forest constraint. Every r_j in (5)
is 1 mod5, so its OWN five charge v5(r_j+1) is zero. If it were a leaf,
r_j=2^h-1; primality forces h prime and ord_(r_j)(2)=h. The condition
5^b_j|h then forces h=5, b_j=1 and r_j=31. Consequently every restoration
at b_j>=2 requires an INTERNAL side root of own five charge zero. At most
one restoration witness can be a leaf, namely 31. This does not assert
that such an internal root must have a non-unit multiplier.

### 5. Scope and prior work

The recurrence and denominator divisibility bound are inherited from
neutral-side-reverse-path-20261208 and side-denominator-translation-20261208.
The order-lifting criterion, stable-denominator supplier chains, and
Wieferich alternative are inherited from exact-denominator-order-20261208.
The new content here is the retained-denominator monotonicity correction,
the exact persistent-factor update certificate, and ordered five-restoration
resources using disjoint actual side trees. Related historical ledger
entries on denominator/cofactor monotonicity and generic source budgets
were searched; no claim of worldwide priority or full archive reproof.

The existence of a stable denominator compatible with full source
completion is still unproved and not excluded. Growing side products,
all-size pure subtrees, arbitrary odd parts of a, fixed-e finiteness and
the original H2 remain open. No new Lean kernel or official checker
acceptance is claimed.

## Part II. Exact first return in the phase-zero argument

The notation A/B is defined anew in this part: A is EVEN, unlike the odd positive-state numerator in Part I. These are separate rational constructions.

### 1. Exact statement and proof

Let p be an odd prime, A/B>0 reduced, A even, B>1 odd, and suppose 0<r=pB-A<B. Put L=ord_B(2), M=2^L, C=(M-1)r/B, and f(t)=Mt-C. C is a positive odd integer. Starting q_0=p, direct telescoping gives

    q_j = p + A(2^(jL)-1)/B.                         (1)

Define

    D = Bp/gcd(A,p),    N = ord_D(2),    tau = N/L.

Since B|D, L|N. The first positive return of the orbit q_j to zero modulo p is **exactly tau**:

* If p|A, then p does not divide B, D=B, and (1) is divisible by p already at j=1.
* If p does not divide A, (1) is divisible by p exactly when Bp divides 2^(jL)-1. This is equivalent to N dividing jL, whose first positive solution is j=N/L.

Thus the universally valid return-height cap is N<=ord_(Bp)(2), with equality unless p|A. Coprimality of p and B is unnecessary for this statement.

When p does not divide B,

    ord_(Bp)(2) = lcm(L,ord_p(2)),
    tau = ord_p(2^L) if p does not divide A;

tau=1 if p|A. In particular ord_p(2)|L also forces tau=1. When p|B, write b=v_p(B). Reducedness gives p not dividing A, M=1 mod p, and

    v_p(C) = v_p(2^L-1)-b.

The map is a nonzero translation modulo p when the right side is zero, giving tau=p and ord_(Bp)(2)=pL. Otherwise it is the identity modulo p, giving tau=1 and ord_(Bp)(2)=L. This is precisely the order-lifting criterion in `exact-denominator-order-20261208`.

### 2. Separation and asynchronous gaps

For any finite or infinite odd-prime ray p_i=2^h_i p_(i-1)-1, p_0=p, h_i>=1, put H_i=sum_(k<=i) h_k and x=p-sum_i 2^(-H_i). For every reduced A/B>0 with A even and B>1 odd, define D and N as above. The phase-zero proof yields

    |x-A/B| >= 1/(B*2^N).                            (2)

For completeness: strict inequality in the opposite direction forces p-1<A/B<p, hence 0<r<B and r odd. Its binary expansion r/B repeats an L-bit block C ending in 1. Matching through N bits forces actual prime-ray endpoints at L,2L,...,N with recurrence f. The last is divisible by p by (1), and is strictly larger than p, a contradiction. An eventual all-one expansion is excluded by the existing prime-return argument. At scale 2^N, the distance of the reduced odd-denominator rational from any integer is at least 1/B. Strictly closer approximation therefore forces the same binary prefix, including at a possible finite-ray boundary.

In the existing asynchronous theorem, freeze every other ray at its last cumulative height K_i<=L_0, with endpoint prime q_i, when those rays have no height in (L_0,R]. Let y=T/prod_(i!=j)(q_i/2^K_i)=A/B reduced. Retain all the existing hypotheses, including A even and B>1 odd. If |prod_i x_i-T|<=E*2^(-m), R<=m, and C_j=1+ceil(p_j(rays-1)+E), then

    R <= ord_(B*p_j/gcd(A,p_j))(2) + floor(log2(C_j B)).

This replaces p_j*ord_B(2). It uses the same product-error estimate; no synchrony, fixed topology, or new gap-existence assumption is introduced.

For an exact terminal pure ray with top q, total height H<a and (2^a+1)=Bq, take A=2^(a-H). Then p does not divide A and

    H < ord_(Bp)(2)                                  (3)

for B>1. The strict sign follows directly: x=q/2^H=A/B+1/(B2^H), so p-A/B and p-x have the same first H binary digits, including when H equals N. Consequently H>=N would contain the forbidden endpoint. Merely substituting into (2) would prove only H<=N. B=1 is outside this lemma and retains its separate existing treatment.

### 3. Actual-E applicability and limitation

For disjoint active tails in an actual E forest, the frozen denominator is B=5^c R_0 prod_(i!=j)q_i and A=2^(k+sum_(i!=j)K_i), where R_0 is the stationary source-root product and k>=1. Unique ordinary supply and disjointness show p_j is different from every stationary root and every other tail endpoint, and p_j is not 5. Thus p_j does not divide B, and p_j does not divide A. The exponent is exactly lcm(ord_B(2),ord_(p_j)(2)).

The same coprimality holds for a single actual terminal ray: if it is nonempty, its seed is already supplied by its parent and cannot also occur in the complementary binary-source factor B; for an empty ray, ordinary squarefreeness excludes a repeated source factor. For a general abstract rational target U/V, disjoint rays only exclude p_j from the other q_i; they do not exclude p_j|V. The universal D-formulation already covers that case.

This refinement does not bound B, the starting prime, the number of tails, or their total pure complexity. It neither produces asynchronous gaps nor rules out dense schedules. It can be vacuous on an actual configuration when the cap exceeds the available precision. Combining it with a denominator-persistence result is legitimate only where the frozen denominator and rational phase have actually been identified; symbolic or virtual side factors do not carry unique-supply exclusions.

### 4. Prior mechanism and novelty boundary

* `Reports/support-cuts-20261204/PATH_PLATEAUS.md`, the effective fixed-cofactor and short-period-trap sections, already return a ceiling multiple of a chosen factor r using ord_(Dr)(2).
* `Reports/path-cofactor-quotients-20261206/PROOF.md` section 3 and `Reports/grouped-path-cofactor-20261206/PROOF.md` section 3 explicitly inherit that product-modulus trap.
* `Reports/prime-reuse-ray-20261206/PROOF.md` Theorems 1-2 and `Reports/fixed-e-joint-valuation-20261208/PROOF.md` section 3 use the coarse affine-permutation return bound of at most the prime modulus. The current `phase-return-gaps-20261208` proof does likewise at its phase-zero seed.
* `Reports/exact-denominator-order-20261208/PROOF.md` already characterizes p|B order lifting and identity/translation through v_p(2^L-1).

The additional deduction is the exact seed-return formula (1), its first-return classification including p|B, and its substitution into phase-zero separation, asynchronous gaps, and the exact terminal bound. The general product-modulus return mechanism is inherited; no claim of worldwide priority or a new resolution of the global obstruction is warranted.

The accompanying standard-library checker enumerates modular affine orbits independently of the closed first-return formula. Its finite arithmetic controls are not prime-ray constructions or H2 witnesses.

Executed result: 13,694 cases, 89,557 modular steps; 1,086 cases p|A, 980 p|B nonzero translations, 58 p|B identities, 9,707 coprime nonconstant returns, and 1,863 other coprime identities. All checks passed. A stable-denominator arithmetic control p=3511, B=3*3511, A=pB-1 returns after L=3510 bits, versus the previous pL=12,323,610 bound. It is not an actual E configuration.

## Part III. An inherited word bound applied to the stable residual

### Statement and definitions

Let B>1 be odd, let 0<A<B be odd with gcd(A,B)=1, and iterate

    h=v2(A+B),       A <- (A+B)/2^h.

All new numerators remain odd, coprime to B, and in (0,B). Put L=ord_B(2), k=ceil(log2 B), and N_k=F_(k+3)-1, where F_0=0,F_1=1. If L>N_k, EVERY such rational pure orbit contains an even height. Consequently every fully matched run of odd heights has total height H<L. This applies for arbitrarily large B and needs no good denominator prime.

### Proof

On canonical representatives 1,...,B-1, multiplication by 2^(-1) modulo B sends an odd A to (A+B)/2. While this representative is even, subsequent steps simply divide it by 2. Thus the displayed map is the first-return map of modular halving to odd representatives. Since gcd(A,B)=1, the halving orbit has exact length L. One complete pure cycle therefore has heights h_1,...,h_m with sum L. Write H_0=0 and H_j=h_1+...+h_j. Composing the recurrence gives

    C=(2^L-1)A/B = sum_(j=0)^(m-1) 2^H_j.

There are no carries. The L-bit word of C repeats to give the binary expansion of A/B. The cyclic gaps between its successive 1s are the heights h_j, in reverse orientation if digits are read from most significant to least significant. If all h_j are odd, every zero gap between successive 1s is even. Hence every linear block of this periodic word has no internal odd zero gap.

Count binary words of length n satisfying that restriction. The all-zero word contributes one. After the first 1, admissible suffixes of length t are counted by F_(t+2): the states record whether the zero suffix has even or odd length; from even, 1 keeps the state and 0 changes it, while from odd only 0 is allowed. These two states have the Fibonacci transition matrix. Summing over the position of the first 1 gives

    N_n = 1 + sum_(t=0)^(n-1) F_(t+2) = F_(n+3)-1,

also for n=0.

The L fractions (2^j A mod B)/B, 0<=j<L, are distinct rotations of the same binary period. Their first k digits are distinct: their mutual distances are at least 1/B>=2^(-k), whereas a common k-digit prefix puts them in one half-open interval of length 2^(-k). Thus an all-odd cycle would require L<=N_k. If L>N_k, any consecutive collection of complete odd-height steps stops before a full cycle, so its total height is <L. This proves the assertion.

The matching hypothesis is essential: this theorem controls the part of an actual path whose heights are determined by the positive rational state. It makes no assertion about a later endpoint beyond the available binary precision.

### Replacement in the existing high-dyadic bound

Use exactly the setup and notation of `exact-denominator-order-20261208/PROOF.md`, section 5: Q is the largest side prime (1 if absent), M=J5^K, r=K+omega(J), and D=ceil(log2(6M)). Define S(B) as in that report. Replace its hypothesis by: every encountered denominator B satisfies

    S(B) is nonempty  OR  ord_B(2)>F_(ceil(log2 B)+3)-1.

The first alternative has the old pure-run bound. The second gives H<ord_B(2)<=B-1, hence H<3QP when B<=3P. For J=1 the old independent parity argument still applies. Therefore the same geometric sum and precision induction give the unchanged bound

    k_source+1 <= 4QM + (r+1)D.

Equivalently, a violation forces an actually visited denominator, before precision fails, satisfying BOTH

    ord_(B rad(B))(2)=ord_B(2),
    ord_B(2)<=F_(ceil(log2 B)+3)-1.

This strengthens the residual necessary condition; it neither bounds J,K nor excludes every such denominator.

### Overlap, verification, and scope

Direct prior: `Research/2026-12-02/gap-automaton/README.md`, section 2, already proves the EXACT count F_(k+3)-1 and the injection by floor(2^k*x/D). Exchanging 0 and 1 gives precisely our language. Both the count and injection are inherited, not new. The present extension applies them to positive side-denominator pure cycles and conjoins the resulting certificate with the stable-order residual. `support-cuts-20261204/PATH_PLATEAUS.md` subsequently uses related finite-word bounds. `exact-denominator-order-20261208/PROOF.md` section 3 already excludes all-odd cycles when v3(B)=1 and 3 does not divide ord_B(2); the present certificate requires neither that condition nor a good prime.

The accompanying standard-library checker enumerates small words and rational orbits, and replays three specified larger denominators. These arithmetic regressions do not prove the all-size statement or classify E solutions. The proof uses no assumption about the list of Wieferich primes. No fixed-e finiteness or H2 solution is claimed.

## Part IV. Source-cofactor audit and the remaining gap

The denominator in Part I is a reduced positive state built from actual side labels. It must not be silently identified with the complementary source factor B=(2^a+1)/q in Part II.

For an ordinary source root q occurring simply, this complementary B is a unitary divisor of 2^a+1. If B>1 and L=ord_B(2), then L divides 2a. For EVERY prime r dividing B,

    v_r(2^L-1) <= v_r(2^(2a)-1)
                 = v_r(2^a+1) = v_r(B).

The reverse inequality follows from B dividing 2^L-1, so equality holds. Thus every source-cofactor prime is a translation witness in the earlier exact order criterion. This is a direct combination of inherited source uniqueness and order lifting, not a new global finiteness theorem.

This does not exclude stable positive side denominators. In the high-dyadic case a is even, so 3 does not divide 2^a+1 or its source cofactor, whereas every positive side denominator in Part I has v3(B)=1. The two denominators are different objects. An additional bridge using the full source equation would be needed.

There is also a quantitative limitation. When ord_B(2)=2a, the refined terminal inequality H<ord_(Bp)(2) is weaker than the already known H<a. The earlier ../terminal-ray-return-20261207/PROOF.md already treats the exceptional proper source period, proves B=1 has no nonempty pure terminal suffix, and proves the stronger one-time return descent. Those facts are not claimed anew here. The ordinary saturation result above therefore does not by itself settle a previously missing case.

All recurrence statements in Part I concern one consecutive interval on which remaining binary precision t exceeds h=v2(A+B) at each processed row. A future actual cost vertex or leaf beyond precision failure cannot be used as if it were already on the matched rational periodic word. Endpoint-return reasoning is valid for a fully matched run; it does not by itself cap a truncated initial run that loses precision first.

The five-restoration inequality forces increasing actual side resources; it does not upper-bound those resources. A fixed retained Wieferich set bounds the finite family of stable denominators, but does not uniformly bound prime seed size or lengths of admissible pure runs. The exact phase bound likewise does not force asynchronous gaps between arbitrary multiple rays. Growing side products, new retained Wieferich factors, repeated stable periods satisfying the small-order word condition, dense multi-ray schedules, and source completion remain unresolved. In particular no uniform leaf bound or internal-exception bound is obtained.

An order-supplier edge alone is not incompatible with disjoint genuine
side trees: the pure leaf trees {7} and {127} are disjoint and satisfy
7 | ord_127(2). This local control does not include a terminal Wieferich
prime or construct a stable E forest. It prevents treating every supplier
edge as an automatic plus-closure collision.

## Verification and reproducibility

Run, using Python 3 and the standard library:

    python3 denominator_check.py
    python3 phase_check.py
    python3 independent_check.py
    python3 word_check.py

The first checker tests exact positive updates, stable-transition certificates, supplier closures, restoration records and a local prime-tree cancellation example. The second independently iterates affine residues and compares their first return against the exact order formula, including p dividing A and p dividing B. The third uses independently factored totient orders, exhaustive small fractions, genuine finite prime rays, direct binary-prefix arithmetic, source cofactors and a separate local-tree reconstruction. The word checker exhaustively counts small words and replays positive rational cycles; the independent checker also validates this language using a different forbidden-pattern implementation and unique-cycle traversal. Exact counts and source/output hashes are in verification.json.

Synthetic stable denominators containing 1093 or 3511 and synthetic restoration sequences are arithmetic controls only. Their complete prime closures do not make them H2 examples. The seven-prime tree in Part I is genuine locally, but it fails the required Fermat-source completion. The numerical controls do not prove the universal theorems; the paper proofs above are the claimed mathematical evidence.

During development the independent enumerator initially included the old side prime 7 again in a proposed new-prime set. Its explicit disjointness assertion stopped that run. The fixture generator was corrected to skip intersecting sets; no mathematical statement was weakened. The final exact runs passed. No Lean/Lake or official checker was executed for these new results, and no formal submission or assignment change was made.

## Literature and source continuity

- Subbarao and Warren, *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9 (1966), 147-153, https://doi.org/10.4153/CMB-1966-018-4. The prior primary-PDF review established finiteness for fixed v2 and fixed number of prime factors, not fixed v5. This turn retains that scope.
- Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317-322, https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf. The squarefree odd-part theorem does not cover 5^e with e>=41. No new extension of Graham's classification is claimed.
- Maciejewski, arXiv:2605.20475v2, https://arxiv.org/abs/2605.20475. The current primary arXiv record was read again; it explicitly does not prove finiteness. The previously audited invalid q|(p-1) to q|(p^e+1) implication remains a reason not to import its claimed global 3-Higgs bridge. No new revision was found in the inspected record.
- The primary AI working report at https://www.erdosproblemaday.com/report/1052, dated 2026-07-29, was read in full. It reports CP-SAT enumeration when every prime-power component is at most 10^7, explicitly computational-only and not finiteness. That computation was not independently rerun here. The present H2 already has 5^e>=5^41>10^7, so that finite component-box claim supplies no upper bound for this branch. Its fixed-component-count argument reprises Subbarao-Warren rather than resolving uniformity.
- The current official statement source https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean was retrieved and still marks global finiteness research-open. Its solved evenness statement is separate. https://www.erdosproblems.com/1052 was retrieved through search indexing; direct opening failed in this turn, so no fresher direct-page access is claimed.
- The exact Fibonacci count and prefix injection are directly credited to [gap-automaton section 2](../../Research/2026-12-02/gap-automaton/README.md); see Part III for the limited new application.
- Local continuity references: ../exact-denominator-order-20261208/PROOF.md; ../phase-return-gaps-20261208/PROOF.md; ../terminal-ray-return-20261207/PROOF.md; ../support-cuts-20261204/PATH_PLATEAUS.md; ../path-cofactor-quotients-20261206/PROOF.md; ../grouped-path-cofactor-20261206/PROOF.md; ../prime-reuse-ray-20261206/PROOF.md; ../fixed-e-joint-valuation-20261208/PROOF.md. Prior broader literature audits remain referenced by the preceding report.
