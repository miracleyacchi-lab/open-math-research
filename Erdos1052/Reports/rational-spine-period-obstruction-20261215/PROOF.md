# Rational-spine period obstruction with unique ordinary prime supply (2026-12-15 JST)

Paper-level partial theorem for arbitrary single-five unitary perfect numbers. High dyadic valuation t=v2(a), t>=2, is constrained by an exact rational residue recurrence along the 3-supplying Fermat root's spine. Arbitrary pure dyadic multipliers 2^h, not just 2 or a fixed modal height, allowed. We obtain a cap independent of the length and nonmodal count when the local charge is bounded and the other child subtree is a chain; an effective sharper finite-state cap; and an extension allowing arbitrary branching along the spine if the side-child labels and charge are bounded and a prime-supply period obstruction holds. No unconditional a,t,X or critical-count bound, no H2 closure, no Lean verification.

## 1. Exact setting; the distinguished 3-bearing root

Consider an actual single-five UPN n=2^a 5^e prod_{p in P}p, a,e>=1, with distinct ordinary odd primes P outside 5. Then

    (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p.

Ordinary prime supply has multiplicity one. An ordinary row p+1=2^h 5^w prod children has h>=1, w>=0 and ordinary child labels strictly smaller than p. The two source forests are disjoint complete forests. X is the total five-charge (direct and row) in the binary source; no bound on X,e, leaves, or individual row multipliers is imposed in this paper theorem.

Let t=v2(a)>=2, b=2^t, u=a/b odd. The Fermat numerator 2^b+1 divides 2^a+1, is 5-free, odd, and is 2 mod3. It is a product of ordinary prime roots. Some such prime p is 2 mod3, and its p+1 supplies the ordinary prime 3. Unique supply forces exactly one such distinguished p. All other ordinary vertices except 3 are 1 mod3 (a second label 2 mod3 would supply 3 again). As ord_p(2)=2^(t+1), p=1 mod2^(t+1), and h_p=1. Its 3-child is a leaf; write

    (p+1)/2=3*5^w_p*J,   J=prod children other than 3,
    3*5^w_p*J == 1 (mod 2^t).                              (1)

J>1: otherwise 3*5^w_p is 3 mod4, contradiction. If J consists of one child q, it has initial rational residue

    q == 1/(3*5^w_p) (mod 2^t).                            (2)

Congruence of integers to rationals always means the denominator is odd and inverted modulo the displayed power of 2.

## 2. Rational state at an arbitrary unary row

Suppose a spine vertex q satisfies q == r/d modulo 2^T, where d=3*5^m, 1<=r<d, r odd, gcd(r,d)=1, T>=1. Initial state in (2) has r=1,d=3*5^w_p,T=t. More generally d may contain other odd factors as in Section 5.

Put h0=v2(r+d), r'=(r+d)/2^h0. These are a positive integer and an odd positive integer respectively; 0<r'<d and gcd(r',d)=1. If T>h0 then h=v2(q+1)=h0 by the congruence. Otherwise T<=h0<log2(2d), a bounded-precision stopping alternative. For a unary row

    q+1=2^h 5^w q_next

with T>h0, the next vertex has

    q_next == r'/(d*5^w) (mod 2^(T-h0)).                   (3)

Cancel common factors of 5 between numerator and denominator to restore coprimality; old 3 is never canceled. The state retains 0<r<d, odd numerator and odd denominator. For w=0 there is no cancellation and d stays fixed. Every vertex along the q-spine is 1 mod3, hence for a unary or leaf row h+w is odd. In particular a pure dyadic unary row w=0 has h odd. This includes arbitrary h>=1, not only h=1.

If q is a leaf, q+1=2^h 5^w. When T>h0, its congruence entails 2^(T-h0) | (d*5^w-r'), a positive nonzero integer. Consequently

    T <= h0+v2(d*5^w-r') < log2(2d^2*5^w).                (4)

This is independent of the length of any preceding path.

## 3. Uniform period obstruction and explicit unbranched-spine bound

### 3.1 Periodic state does NOT imply a periodic prime chain

For d=3*5^m, consider the permutation inverse doubling modulo d on reduced residue classes in {1,...,d-1}. On an odd representative r, one inverse-doubling step is (r+d)/2. Repeatedly halve if the resulting representative is even. The first odd representative is exactly (r+d)/2^h0, with h0=v2(r+d). Thus the pure dyadic unary state update is the induced first-return map of inverse doubling to odd representatives. It is a permutation on those representatives. The cumulative dyadic height for one return to r is exactly

    L_m=ord_d(2)=2 (m=0), 4*5^(m-1) (m>=1).               (5)

The formula follows from ord_3(2)=2, ord_5(2)=4, v5(2^4-1)=1 and the elementary prime-power lifting law (or the binomial expansion raising to successive fifth powers). In particular L_m even, 3 does not divide L_m, and v3(2^L_m-1)=1 (since 2^2=1+3, binomial or LTE). The order divides the return time; specifically every odd visit along one full basic orbit is a first-return iterate, and the full return to the initial odd r occurs after exactly L_m basic steps, never after an overshooting step.

Suppose a segment of pure w=0 unary rows follows this full period while there is enough precision at every step, i.e. T>h0 at each transition. Algebraically composing the AFFINE integer row equations and the rational state updates, not just congruences, gives for its starting and ending actual labels Q,Q':

    Q' - r/d = 2^(-L_m)(Q-r/d),
    2^L_m Q'=Q+(2^L_m-1)r/d.                              (6)

Both labels are 1 mod3. The constant on RHS is integral, and is nonzero mod3 since v3(2^L_m-1)=v3(d)=1 and 3 does not divide r. Reducing (6) modulo 3 contradicts Q,Q' both 1 mod3. Hence a fully determined pure segment can consume strictly LESS than L_m dyadic units. This exact contradiction does not require prime distribution, primality conjectures, or bounded run length. A partial low-precision transition is accounted for by the stopping alternative, not inferred to follow the orbit.

### 3.2 Charge-summed cap even for arbitrary nonmodal count

Consider the special p of Section 1 with exactly one other child q, and follow the ordinary subtree as long as it is a chain (all rows before terminal have exactly one ordinary child). Let W be any upper bound on the total five-charge of the root p and every row followed, including the terminal row if reached. In particular W<=X when W is chosen to be the actual local charge. A branch encountered in the q-subtree stops this process; if the whole subtree is a chain, it ends at a leaf.

At any visited state m<=c, where c is the sum of w at p and all already processed spine rows. This is true initially and by (3). When a positive w unary row is processed, c increases by >=1. Thus the separate pure unary segments have distinct c values in {0,...,W}. The nondecreasing L_c bounds their period L_m. Summing (5) over all c gives

    sum_(c=0..W) L_c = 5^W+1.

The total dyadic height of processed pure unary rows is bounded by this sum (strict for nonempty segments). Each positive-charge unary step at current c consumes at most h0<log2(2d)<=log2(6*5^c)<3+3c. Those c are distinct and lie in 0,...,W-1. Their total height is at most 3W(W+1)/2.

Run this procedure as long as residual T>5+5W. In that range no insufficient-precision stop is possible since h0<log2(6*5^W)<5+5W. Nor can the current row be a leaf, by (4) with m+w<=W:

    log2(2d^2*5^w)=log2(18)+(2m+w)log2(5)<5+5W.

The process can end at a branching vertex instead, where (3) is not a single-child recurrence. Otherwise precision eventually becomes <=5+5W because the tree is finite and leaf impossible in the high-precision range. Thus if the whole q-subtree is a chain,

    t <= B_spine(W)=5^W + 3W(W+1)/2 + 5W + 6.             (7)

No limit on nonmodal row heights, number of uncharged rows, total ordinary vertices elsewhere or e. More locally if t>B_spine(W) and the root has only one other child, a first branch must occur before residual precision falls to <=5+5W, provided the charge of the preceding path is <=W. Indeed the height consumed up to there is bounded as above by 5^W+1+3W(W+1)/2. The alternative of root p already having >=2 other children is always permitted.

This constrains t, NOT the odd factor u of a. It does not imply finiteness for unrestricted W or a general branching subtree.

## 4. Exact finite-state upper bound for the no-branch case

The previous cap is purposely large. We can tighten it using the parity h+w odd and the exact terminal v2 in (4), without bounding chain length. Define U(m,r,B), for 0<r<d=3*5^m odd and coprime, B>=0 remaining allowed five-charge after reaching q. It is an upper bound on T for which a terminal/chain completion is possible (ignores many actual prime constraints, so it is not a sufficient realizability test).

Enumerate the pure first-return states r_i starting at r, with consumed height H_i. At each state let h=v2(r_i+d), z=(r_i+d)/2^h. Keep the following candidate upper bounds for initial T:

    H_i+h                           (insufficient precision),
    H_i+h+v2(d*5^w-z)               (leaf, 0<=w<=B, h+w odd),
    H_i+h+U(m_new,r_new,B-w)         (positive-charge unary, 1<=w<=B, h+w odd).

The latter uses the reduced denominator/numerator of z/(d*5^w). Continue the pure unary option to z, H_i+h only when h is odd; stop before returning to an already visited residue. A full pure cycle with sufficient precision is impossible by (6); if precision runs out earlier the first candidate handles it. If h is even, a fully determined pure unary row would violate mod3, so terminate the pure-part iteration there. There are finitely many pure residue states and all recursive calls spend positive charge B. Set U equal to the maximum candidates. Induction on B, together with decomposition of any actual chain at its first positive charge, proves the upper bound for every possible chain. No assumption on actual prime values or numerical exponent search.

Starting root charge w_p may range from 0 to W, so define

    T_exact(W)=max_(0<=w_p<=W) U(w_p,1,W-w_p).              (8)

Then t<=T_exact(W) for all such unbranched 3-bearing subtrees. Formula (8) is finite, exactly computable for every integer W, universal under the stated chain hypothesis. It is a conservative automaton upper bound, not the maximum of actual UPNs. The attached check.py computes:

    W:          0  1  2   3   4   5   6   7   8
    T_exact:    2  6  8  11  14  21  38  42  52
    W:          9  10  11  12  13  14  15  16
    T_exact:   72 103 109 113 116 132 150 165

For the official H2 the only permitted t>=2 are 20,24,>=33. In an unbranched 3-bearing subtree, W<=4 forces t<=14 and hence excludes all those high dyadic layers. W<=5 rules out t>=24; W<=6 rules out t>=39. These are conditional on the LOCAL structure and charge, not exclusions for the whole H2 or all W.

## 5. Extension to spine with multiple branches and bounded side labels

Choose any descending spine from the distinguished p through a child other than 3 down to a terminal ordinary leaf. Other ordinary child labels at each visited row (except the initial 3) are called side children; let R be their product, r_count their number, and B0=max(3, all side child labels). They are distinct, disjoint from the spine, ordinary primes outside 3,5. Let W bound the total charge of the spine including p and its terminal leaf, not the charges in the side subtrees.

At p equation (1) yields the rational state for chosen child with d=3*5^w_p times product of other side children at p. At a row with chosen child q_next, let S be the product of its side children. Then (3) holds with d*5^w*S in place of d*5^w, after reduction. Since all earlier denominator factors were coprime to the previous numerator, they remain coprime to r'=(r+d)/2^h0. Only new odd denominator factors can cancel. In particular 3 persists to exactly exponent one and every ordinary denominator prime is squarefree and already supplied as an off-spine child at an earlier visited vertex. Every actual label on the continuing spine avoids both 0 and -1 modulo each such ordinary prime: it cannot equal or be divisible by the off-spine prime, and cannot supply it again.

Let D=3*5^W*R, all rational-state denominators divide D. At a segment having no side factor and w=0, d is fixed, rational state orbit cumulative basic length L=ord_d(2). If some ordinary prime l|d satisfies

    v_l(2^L-1)=v_l(d)=1,                                   (9)

the same computation as (6) gives a nonzero translation modulo l at each full return. Consecutive full-period endpoint residues are an arithmetic progression with nonzero step mod l. They cannot avoid both 0 and -1 for l-1 consecutive endpoints. Hence a fully determined pure segment consumes strictly less than (l-2)L dyadic units (including the initial endpoint, l-2 cycles would create l-1 endpoints). This generalizes Section 3.1, with l=3 giving one period.

A sufficient situation where (9) always holds:
* d has no ordinary prime factor other than 3: use Section 3.1.
* d has a largest ordinary prime l>=7 (also largest prime factor of d) with 2^(l-1) != 1 mod l^2. Since d's ordinary prime factors are squarefree, ord_d(2) is the lcm of prime-power orders, none divisible by l: the order mod l divides l-1 and the orders at smaller primes divide k^(s-1)(k-1). With ord_l(2)|L and l not dividing L, the binomial lifting identity gives v_l(2^L-1)=v_l(2^ord_l(2)-1)=1 by the stated non-Wieferich condition.

Thus if all side child primes satisfy that condition (for example all <=1000, verified by elementary trial primality and modular exponentiation in check.py), every state meets (9), irrespective of number of branching vertices. In fact the finite box can be enlarged to 10^6: the exact Eratosthenes sieve and modular exponentiation through 10^6 in check.py find exactly two odd prime exceptions, 1093 and 3511. Neither can be a side child in the distinguished spine (or any prime in a side subtree): the verified prime chains 1093 -> 547 -> 137 -> 3 and 3511 -> 439 -> 11 -> 3 follow from divisibility of each row's p+1 by the next ordinary prime. This would supply the already supplied 3 a second time. Therefore all genuine side child primes <=10^6 satisfy the needed non-Wieferich condition. This finite box result is exact, not an assertion about untested primes above it. More generally check (9) for the actual denominators, with no assumption on all side primes.

Each pure segment consumes less than B0 D since l<=B0,L<=D. Each interrupted nonpure step w>0 or S>1 consumes at least one new charge unit or at least one distinct side child, hence at most W+r_count such steps. As in Section 3 use h0<log2(2D); terminal congruence gives T<log2(2D^2) because d*5^w<=D. With H0=ceil(log2(2D)), if T>2H0 no precision-stop or terminal possible. There are at most W+r_count+1 pure segments before the terminal/precision-stop and at most W+r_count interruptions. Therefore

    t <= (W+r_count+1) B0 D + (W+r_count+2) H0.            (10)

This is an explicit upper bound independent of all spine lengths, and allows arbitrary branch structure outside the spine, arbitrary exponents of pure dyadic unary multipliers, and arbitrary other side-forest complexities. A uniform small label bound on sides, e.g. <=10^6, bounds R and r_count by the product/count of those finitely many primes because prime supply is unique. It therefore gives a uniform conditional t bound in terms of W and the side-label bound; it does not require an a priori bound on number of branch vertices along such a spine. This does NOT handle arbitrary side primes or states that fail (9), and it does not bound the odd part of a or W.

## 6. Context, evidence, open obstruction

- Official H2 exact definition retrieved 2026-12-15: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 . The target is an absolute a bound; our bound is on t under structure/charge hypotheses. All-size paper-level deductions, not official H2 or its children solved.
- Previous related local research: https://github.com/miracleyacchi-lab/open-math-research/blob/76789258a981a0d7b2f37260b65c1f8e33ea4896/Erdos1052/Reports/fermat-extension-rigidity-20261215/PROOF.md (critical-count cap/local atom proliferation); https://github.com/miracleyacchi-lab/open-math-research/blob/64949dd8775e2716a871a212ca0e650a4153af30/Erdos1052/Reports/atomic-one-source-peeling-20261215/PROOF.md (earlier 3-protected dyadic valuation estimate). The present prime-supply period argument does not use Matveev or the critical-count assumptions.
- Foundational Subbarao and Warren, 1966, https://doi.org/10.4153/CMB-1966-018-4; Graham's squarefree odd-part analysis, 1989, https://www.fq.math.ca/Scanned/27-4/graham.pdf.
- Checked recent Maciejewski preprint https://arxiv.org/abs/2605.20475v2 and https://arxiv.org/html/2605.20475v2 . Its bounded box and 3-Higgs p-1 discussion are distinct from our p+1 supply recurrence. We do NOT assume that ordinary UPN primes are 3-Higgs or use any conditional divisor-level conjectures.
- No comprehensive priority audit, no new UPN, no Lean kernel verification. The remaining obstructions include unbounded local charge, unbounded side labels or failed period condition, arbitrary odd part of a, and absence of unconditional critical/leaf count bounds. Local t bounds are not absolute bounds on a. Finite exact arithmetic controls in check.py validate the finite-state recurrence/table, ordinary-prime modular drift conditions and sample congruence transitions; not substitutes for the general argument.

Verification: two executions matched byte for byte. Exact recurrence for W=0..16 (149,819 cached states); independent recursive recurrence for W=0..10; all 17 reduced residue cycles over m=0..8 (390,625 odd-state visits); 165 small-prime direct checks, 78,497 odd primes through 10^6 by exact Eratosthenes sieve and modular exponentiation with both non-Wieferich exceptions excluded by the displayed child chains; 1,200 general denominator drift profiles; 2,503 generated exact residue transition profiles. Numerical profiles are not asserted prime or UPN; the finite prime enumeration alone is exact.
