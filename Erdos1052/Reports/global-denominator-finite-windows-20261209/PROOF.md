# A terminal-denominator bound gives a uniform prime-root bound

2026-12-09 JST. M/C/O. Conditional theorem for all sizes. No uniform terminal-denominator bound is claimed.

## Exact target and companion results

This continues main `8fce9869f5119f5db005f9c09622873df65e7c8a`, ledger blob `dfff968fde1160b6bb35100d5141e4fae08dd0c9`. A later main `04f9a82df723f033dd932bb7009a6b50fa2d8de5` had the same ledger and contained storage-maintenance updates, which are preserved. The exact saved target is [H2](../h2-further-proof-20261207/TARGET_H2.txt), declaration blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`. Both parities of e, e>=41 and every original congruence/divisibility filter remain unchanged. The goal remains an absolute bound on a; none is claimed here.

Throughout, an actual E configuration means positive integers a,e and a finite set P of distinct primes outside {2,5} satisfying

    (2^a+1)(5^e+1) product_(p in P)(p+1)
      = 2^(a+1) 5^e product_(p in P)p.                 (E)

Ordinary valuation one makes each ordinary prime have exactly one supplier, among the two sources and the rows p+1. Its factors are smaller than p. Thus the rows form complete disjoint genuine prime forests. An ordinary prime means a prime other than 2 and 5. A pure unary row means p+1=2^h q, with q an ordinary prime, so no five factor or side child is removed. The leaf row has virtual next label 1, which is never treated as prime.

This note proves a whole-path terminal-denominator criterion and its fixed-e consequence. Two companion deductions use the exact same target:

- [FINITE_WINDOWS.md](FINITE_WINDOWS.md): the old mod-five transition graph and finite-word injection give an explicit sublinear side-product budget, retaining stable short-order denominators as an unresolved alternative.
- [TERMINAL_SOURCE.md](TERMINAL_SOURCE.md): actual binary-source pure suffixes satisfy an unconditional bound H=O(B^(7/25)+log B) in their complementary source cofactor B. The source classification and old certified alphabet are inputs, not newly claimed discoveries.

The provenance and primary-source limits are in [SOURCE_REVIEW.md](SOURCE_REVIEW.md). No new Lean kernel, axiom-audit or official checker success is asserted. The already merged official reduction PR169273 does not prove its two still-open structural children.

## 1. Genuine path and exact shift

Let p_0=r,p_1,...,p_(ell-1) be odd primes different from 5, and put
p_ell=1. These are a complete root-to-leaf path in a genuine plus-closed
ordinary-prime tree. At each row write

    p_i+1 = m_i p_(i+1),     m_i=2^h_i 5^w_i J_i,

where h_i>=1, w_i>=0, and J_i is the product of the ordinary prime
roots of the side trees at this row. The final row has J_(ell-1)=1.
Ordinary unique supply is assumed: the side-prime factors across all
the J_i are distinct and disjoint from the path primes. There is no
bound on their sizes or on the complete side trees. Let sum_i w_i<=K,
where K is a nonnegative integer.

Put x_0=1, x_(i+1)=(x_i+1)/m_i, R=r-1 and
T_i=product_(j<i)m_j, with T_0=1. Induction gives, for every state,

    0<x_i<=1,    p_i-x_i=R/T_i,
    B_i=den(x_i)=T_i/gcd(R,T_i).                         (1)

Here den is the positive reduced denominator. Indeed the initial
difference is R and each row divides it by m_i. The denominator formula
then follows because p_i is an integer. Also x_i<=1 follows from m_i>=2.
If x_i=A_i/B_i in lowest terms, the entirely equivalent update is

    B_(i+1)=B_i m_i/gcd(A_i+B_i,m_i).                    (2)

Thus B_i divides B_(i+1) globally, including even-denominator states.
There is no binary-precision or matched-window assumption in (1)-(2).

Fix any integer N with B_ell<=N. Necessarily N>=2: if B_ell=1, then
every B_i=1 and hence every x_i=1, whereas the last row has
m_(ell-1)=p_(ell-1)+1>=4 and sends x_(ell-1)<=1 to x_ell<=1/2.

## 2. A bounded multiplier at EVERY actual row

Since B_i divides B_ell, every positive x_i=A_i/B_i is at least 1/N.
Consequently

    m_i=(x_i+1)/x_(i+1)<=2N                             (3)

at every row. In particular the actual leaf prime satisfies

    p_(ell-1)=m_(ell-1)-1<=2N-1.                        (4)

Every side prime is at most 2N. Define s=pi(2N), the number of primes
not exceeding 2N; this deliberately overcounts the possible ordinary
side labels. Unique supply bounds the number of rows having J_i>1
by s. There are at most K rows having w_i>0. Thus at most K+s rows
are nonpure, where a pure row means w_i=0 and J_i=1.

## 3. At most K+s+floor(log_2 N)+1 marked prefix rows

Remove the last row, so the remaining path ends at the actual prime
p_(ell-1), not at the virtual label 1. Mark a row of this prefix if:

1. it is nonpure;
2. its denominator changes strictly, B_(i+1)>B_i; or
3. it is pure with constant denominator and changes an odd numerator
   to an even numerator.

There are at most d=floor(log_2 N) rows of type 2, because the positive
denominators form a divisibility chain starting at 1 and each strict
increase multiplies the denominator by at least 2.

There is at most ONE row of type 3. If B is odd and A is even, then
A+B is odd, and division by an even m makes the next reduced denominator
even. An even denominator remains even forever by (2). If B is even,
coprimality makes A odd, and again A+B is odd, so the next denominator
strictly increases. Thus after the first odd-to-even numerator transition
with constant denominator, no later row can have this type.

Equivalently, (1) makes the boundary especially explicit. Let V=v2(R)
and H_i=v2(T_i), strictly increasing with i. When H_i<V both A_i and
B_i are odd; when H_i=V the denominator is odd and the numerator is
even; when H_i>V the denominator is even and the numerator is odd.
The equality state can occur at most once.

The number of marked prefix rows is therefore at most

    M = K + pi(2N) + floor(log_2 N) + 1.                (5)

All remaining consecutive blocks are pure, have a constant odd
denominator B<=N, and have odd numerators at all their states. If B>1,
their transitions are exactly

    A -> (A+B)/2^v2(A+B),    0<A<B, gcd(A,B)=1.         (6)

Indeed a pure constant-denominator row has 2^h dividing A+B, and its
odd output forces h=v2(A+B). A constant B=1 block instead has x=1
and m=2 throughout. No other type of unmarked row is possible.

## 4. Prime return bounds a pure block from its actual bottom prime

For odd B>1, (6) is the first-return map to odd representatives in the
permutation of reduced residues given by halving modulo B. A full
cycle has total binary height L=ord_B(2), and L<=B<=N. For B=1,x=1,
use L=1 and its single height-1 step.

Consider any unmarked block, and let p be its actual bottom prime.
Moving upwards one rational cycle gives an integer affine map

    f(y)=2^L y-c,    c=(2^L-1)A/B,                     (7)

where A/B is the rational phase at the bottom. The same formula gives
c=1 in the special B=1 case. Since p is odd, f is a permutation modulo
p. Its orbit starting at 0 returns to 0 within at most p iterations.
If the actual block contained p complete rational cycles, one of the
corresponding actual prime ancestors would therefore be divisible by p.
That ancestor is strictly greater than p, since every reverse row is
y -> 2^h y-1 with h>=1 and y>=3. This is impossible.

The actual block consequently has total height

    H_block < p L <= pN,
    p_top < p * 2^(pN).                                (8)

A total height at least pL necessarily includes p complete cycles from
the bottom, since its height word is exactly periodic. The displayed
root bound also safely covers an empty block. This argument requires
neither a good denominator prime nor any non-Wieferich assumption.

## 5. Explicit all-size conditional bound

For fixed integers N>=2 and K>=0 define M by (5) and

    P_0=2N,    P_(j+1)=2N * P_j * 2^(N P_j).           (9)

Then every genuine path with B_ell<=N and total five charge at most K
has

    r < P_(M+1).                                      (10)

To prove this, start backwards from the leaf prime p<2N. The prefix
contains at most M marked rows and at most M+1 unmarked blocks. A block
has the bound (8); crossing a marked row backwards multiplies its
bottom prime by less than m_i<=2N. Thus one block followed by one marked
row is bounded by one application of (9). The final block needs only
P -> P*2^(NP), which is smaller than (9). The map in (9) is increasing
and larger than its argument, so M+1 iterations also cover every
shorter pattern and empty blocks. The case of a one-prime path has an
empty prefix and is already covered by (4).

The bound is intentionally very large; its purpose is uniform finiteness
for bounded N and K, with no imposed depth, height, side-prime cutoff,
branching bound, or list of Wieferich primes. Unique ordinary supply is
essential to the particular marked-row count used in (5).

## 6. Application and exact unresolved point

For an actual E forest, the path five charge is at most e. To make a
whole-source corollary without a primitive-divisor theorem, let R_2 be
the genuine ordinary roots of the binary source and define

    D(E)=max({2} union {min_gamma den(x_end,gamma): r in R_2}),

where the minimum ranges over complete prime paths gamma from r and
each path uses its own x_0=1. The convention 2 also covers R_2 empty.
For integer D>=D(E), put

    C(e,D)=F_D^(e+pi(2D)+floor(log_2 D)+2)(2D),
    F_D(P)=2D * P * 2^(DP),

where the superscript denotes iteration, not exponentiation. For each
binary root choose one minimizing path; (10), with K=e,N=D, gives r<C.
Ordinary unique supply gives the exact source factorization

    2^a+1=5^c product_(r in R_2)r,    c=v5(2^a+1).

The inherited elementary bound c<=2 now gives

    2^a+1 <= 25*C(e,D)!,                               (11)

and hence an explicit a bound at bounded e,D(E). The empty-root case
also satisfies (11). For completeness, c>=3 would force a=50u with u
odd, so both 41 and 101 divide the binary source; their rows 42 and 102
both supply 3, contradicting unique supply. This is the existing
charged-denominator-fibers-20261207, section 1 argument, not a new
restriction. The stronger archived c<=1 result is unnecessary here.

At fixed e, a uniform bound for D(E) therefore implies finiteness of
actual E configurations: (11) bounds a, and the two numerical source
values determine their finite ordinary descendant closures. Conversely,
finitely many actual E configurations plainly have bounded D(E). Thus
this is an effective sufficient statistic for the remaining fixed-e
question. It does not prove that this statistic is bounded.

No uniform N is proved. The terminal denominator includes its possible
power of 2 after the odd-state precision boundary. Bounding an odd
stable denominator inside an initial matched window, or bounding the
retained Wieferich alphabet there, does not bound this full terminal N.
Allowing N or K to grow therefore remains outside (10). In particular
this theorem alone proves neither fixed-e finiteness nor Erdős1052.

The exact recurrence and ordinary unique-supply setup continue
denominator-persistence-return-20261208, Part I. The affine permutation
return is inherited from prime-reuse-ray-20261206, fixed-e-joint-valuation-
20261208, phase-return-gaps-20261208 and denominator-persistence-return-
20261208, Part II. The new bridge in this note is the whole-path shift
with x_0=1, its terminal-denominator control of EVERY row multiplier and
the actual leaf, and backward propagation across the finite marked-row
decomposition. No worldwide-priority claim is made.

The accompanying checker verifies finite genuine local trees and
independent rational-cycle controls. These are not full source-balanced
E examples and do not replace the all-size proof above. In particular
2113 -> 7 -> 1 is an intentional endpoint control: its complete tree
has side root 151 with child 19, and the rational states are
1,1/151,19/151. The final pure row is unmarked by the three categories,
which is why it is explicitly removed before applying prime return.


## 7. Exact continuation of the previous positive side state

The denominator formula also identifies every cancellation. For any ordinary side prime q, unique supply makes v_q(T_i) either zero or one. Once q has entered a multiplier, q remains in B_i exactly when q does not divide r-1. A cancelled new side factor divides r-1; an already retained factor can never cancel later. For the exceptional primes,

    v5(B_i)=max(0, sum_(j<i) w_j-v5(r-1)),
    v2(B_i)=max(0, sum_(j<i) h_j-v2(r-1)).

These are exact global statements, not just bounds during a precision-valid interval. The old high-dyadic root normalization r+1=2 B0 p0, x0=1/B0 is the state immediately after the root row of the present x0=1 formulation. Thus the previous positive-state arguments embed into this general path without changing the actual multipliers.

The boundary is essential. In the genuine local tree with root 281921 and selected path

    281921 -> 2473 -> 1237 -> 619 -> 31 -> 1,

the exact states are

    1 -> 1/57 -> 29/57 -> 43/57 -> 5/57 -> 31/912.

The last ACTUAL multiplier is 32. The denominator changes from 57 to 912 after the precision-valid odd-state rule ceases to describe the actual row. Here r-1=281920, v2(r-1)=6 and total path height is 10; the terminal denominator has v2=4. The full local tree also includes side leaves 3 and 19 and has abundance 409600/281921<2. It is a local prime-tree control, not a source-completed E or H2 solution.

In particular, a bound for odd stable denominators in an initial matched interval does not supply the terminal N required in section 5. The general formula removes the interval restriction for denominator persistence; it does not extend odd-state multiplicative-order arguments to even denominators.

## 8. Verification scope

The three included standard-library checkers are small regressions of proof boundaries and exact constants. `check_path.py` checks complete genuine local trees and both odd/even terminal states, explicitly excluding the leaf row from every prime-ended block. `check_words.py` independently checks binary language counts, the mod-five graph, rational cycle heights/window bounds, and the post-precision example. `check_terminal.py` checks local binary-source controls and the rational constants used to convert the inherited alphabet certificate to a finite-window bound.

[verification.json](verification.json) records exact results and SHA256 hashes. The 22275-state inherited matrix certificate is read and reused, not recomputed. Finite local trees and source-prime controls are not full E/H2 witnesses, and finite regressions do not prove the all-size theorems. Separate mathematical review checked the complete-path endpoint, the single parity boundary, the source-return cases, binary orientation, 21-row deletion count, and quantitative constants.
