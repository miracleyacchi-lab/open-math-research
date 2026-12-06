# Finite certificates for odd source obstructions

Date: 2026-12-06 JST. Mathematical proof with finite exact checks.
Status: the archived H2 and Erdős #1052 remain OPEN; no new Lean execution.

## 0. Continuity and the question addressed

Start main: 5dae4e70c4ff0c6331cb6eec7156e09d9b58551f.
Start ledger: 48c5f709af32b69d5365c8353746e21150a2b805.
The exact target remains
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.
Its source blob is b4cacd7f1dd8fc29de375938c713eb77fdb3a623;
the declaration blob is b9ea54b770ec502f2dc5884bfa3e4178546b9985.
The target includes both parities of e, assumes e>=41, and assumes
Odd e implies e % 6 = 1, together with the other archived restrictions.
We do not strengthen these hypotheses.

The preceding report controls the dyadic part of a source root's order
along a fixed path. Here we hold b=2^v2(a) fixed and study the odd part
u=a/b. The result is an exact description of finite source obstructions
and a bound on how many cyclotomic packets a certificate needs. It is
not a bound on the packet indices, root labels, u, or a.

Forced descendants and repeated-prime obstructions are classical:
Graham (1989), pp.317-318, already gives the example
43 -> 11 -> 3 conflicting with the source prime 3 at a=7.
The repository's source-order, source-free-prefix, leaf-packet,
charged-order, and stable-core results already transfer such
obstructions to odd multiples. The present report combines these
principles into a complete packet criterion, an explicit support bound,
and a precise limitation of finite fixed-divisor sieves. No worldwide
priority claim is made.

## 1. Exact equation and ordinary capacity

For the repeated-prime-5 branch write

\[
N=2^a5^e\prod_{p\in P}p,\qquad a,e\ge1,
\]

where P is a finite set of distinct primes outside {2,5}. Unitary
perfection is exactly

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p.                       \tag{1}
\]

An **ordinary prime** means a prime outside {2,5}. Each ordinary prime
on the right of (1) has exponent one. Consequently all source and
ordinary-row contributions to that prime, taken together, must total
exactly one. The two source integers are 2^a+1 and 5^e+1.

For any positive integer T define C(T) as follows. Start with every
ordinary prime dividing T. Whenever p has been included, include every
ordinary prime dividing p+1. Take a set of labels; a repeated traversal
does not create another copy of a row. This process terminates:
an ordinary q dividing p+1 satisfies q<p for every ordinary prime p.
The finite set C(T) is the intrinsic ordinary closure of T.

For q in C(T), let

\[
s_T(q)=v_q(T)+\sum_{p\in C(T)}v_q(p+1).             \tag{2}
\]

Call T **ordinary-admissible** if s_T(q)=1 for every q in C(T).
Every s_T(q) is already at least one by the definition of closure, so
failure means an oversupply. This definition records source
multiplicity and row multiplicity; merely testing whether a graph has
distinct labels would miss both.

If ordinary-admissible, C(T) is a forest whose true roots are the
ordinary prime divisors of T. Every nonroot has a unique ordinary
parent, and each edge points from a larger prime to a smaller prime.
Write

\[
w(T)=v_5(T)+\sum_{p\in C(T)}v_5(p+1).               \tag{3}
\]

This is a nonnegative integer. For the binary source of an exact
solution, C(2^a+1)=D_2 and w(2^a+1)=X, the previously defined transfer
parameter.

One may also fix an ordinary-admissible background forest F, for
example F=C(5^e+1) when that source is ordinary-admissible. Compatibility
with this background means C(T) intersect F is empty. It concerns
ordinary supply only; it does not impose the remaining 2- and 5-adic
equalities in (1).

## 2. A general factor lemma

### Lemma 1: pairwise disjointness is exact

Let T_1,...,T_r be positive integers and T=product T_i. Then T is
ordinary-admissible if and only if:

1. every T_i is ordinary-admissible;
2. C(T_i) and C(T_j) are disjoint for distinct i,j.

In this case C(T) is their disjoint union and

\[
w(T)=\sum_i w(T_i).                                \tag{4}
\]

**Proof.** Intrinsic closure gives C(T)=union C(T_i). If T is
ordinary-admissible, the source contribution and rows used in (2) for
any one T_i are also present in the full configuration; thus each T_i
must be ordinary-admissible.

Suppose two individual closures intersect. Choose their largest common
label q. Within each admissible forest q has one supplier: either the
corresponding source factor or an ordinary parent. These suppliers
must be different. Two source-factor contributions are added
separately in v_q(T). A source contribution and an ordinary parent are
different rows. If both suppliers were the same ordinary parent p,
then p>q would lie in both closures, contrary to the choice of q.
Therefore q has at least two full suppliers, a contradiction.

Conversely, if the individual closures are admissible and disjoint,
each ordinary row belongs to just one closure, and a source factor
cannot contribute to another closure without making the closures
intersect. Each ordinary label therefore has exactly its one supplier.
Equation (4) follows by additivity of v_5 on the source product and
disjointness of the row sets. QED.

With a fixed background F, append the requirement C(T_i) intersect F
is empty for every i. The same proof gives the exact ordinary
compatibility criterion for the combined source and background.

This lemma rules out a new three-factor obstruction after every
one-factor and two-factor ordinary-capacity test has passed. It says
nothing of this kind about the separate additive 5 budget.

## 3. Cyclotomic packets in a fixed dyadic layer

Fix b=2^k, k>=0, and write a=bu with u positive and odd. For every odd
d>=1 define

\[
Q_d=\Phi_{2bd}(2),\qquad C_d=C(Q_d).                 \tag{5}
\]

Then

\[
2^{bu}+1=\prod_{d\mid u}Q_d.                        \tag{6}
\]

Indeed in (2^(2bu)-1)/(2^(bu)-1), the uncancelled cyclotomic indices
are precisely 2bd with d dividing u. In particular every divisor of u
must be present. Choosing a few compatible packets is not a
completion test for the full source.

Call an index d usable if Q_d is ordinary-admissible and C_d avoids
the fixed background F. Join two distinct usable indices when their
closures are disjoint. A finite set of usable indices is compatible
exactly when every pair is joined; in combinatorial terminology this
is a flag complex.

For each usable d put

\[
w_d=v_5(Q_d)+\sum_{p\in C_d}v_5(p+1).               \tag{7}
\]

The direct term v_5(Q_d) is essential. For example b=2,d=1 gives
Q_1=5, an empty ordinary closure but weight one.

### Theorem 2: exact packet criterion

The source 2^(bu)+1 is ordinary-admissible and avoids F if and only if
all indices in Div(u) are usable and their closures are pairwise
disjoint. When this holds,

\[
X(u)=w(2^{bu}+1)=\sum_{d\mid u}w_d.                 \tag{8}
\]

Thus, for a fixed integer budget B>=0, the source is ordinary-admissible,
avoids F, and satisfies X(u)<=B if and only if this divisor family is
compatible and its total weight is at most B.

**Proof.** Apply Lemma 1 to every factor in (6). QED.

### Warning: a raw packet root need not have the packet's order

At b=1, Q_1=Phi_2(2)=3 and Q_3=Phi_6(2)=3. The packet Q_3 by itself
is ordinary-admissible, but ord_3(2)=2, not 6. Div(3) activates both
packets and the full source 2^3+1=9 fails. A primitive-order assumption
on every raw candidate packet would discard the mechanism causing
this obstruction.

For a full ordinary-admissible divisor family, the ordinary prime
roots of Q_d do have order exactly 2bd. This is an existing
charged-order observation, not an additional unproved assumption.
A proof and its multiplicity explanation appear below.

## 4. Bounded support for every failure

Fix b, an admissible background F, and an integer B>=0. A positive odd
u is bad if it fails at least one of the three conditions in
Theorem 2.

### Theorem 3: a certificate using at most max(2,B+1) packets

Every bad u admits a nonempty subset S of Div(u), of size at most
max(2,B+1), with g=lcm(S), such that **every odd multiple of g is bad**.
More precisely one of the following witnesses suffices:

| Cause | Selected packets | Certificate |
|---|---:|---|
| Internal oversupply or contact with F | 1 | An unusable d |
| Two packet closures intersect | 2 | Distinct usable d,f with C_d intersect C_f nonempty |
| Total 5 contribution exceeds B | At most B+1 | Compatible packets of positive weight whose weights sum to more than B |

The size bound is on the number of packets selected. It does not bound
the integer g, the prime factors of g, the primes in those packets,
their descendant paths, or the size of a fully expanded certificate.

**Proof.** If an unusable index occurs, select it. If two usable packets
intersect, select that pair. Every odd multiple of their lcm activates
these same packets, so ordinary compatibility fails, possibly with F.

Otherwise Div(u) is compatible and its weight sum exceeds B. Select
positive-weight packets until their sum first exceeds B. If at least
B+1 are available, the first B+1 suffice because each weight is at
least one; if fewer are available, all of them already suffice.
Hence a subset of at most B+1 works.

Any odd multiple v of g activates all selected indices. It may
activate additional packets. If those cause an ordinary violation,
v is bad already. If ordinary capacity holds, all weights add by (8),
and the selected weights alone exceed B. Additional packets cannot
lower the sum. QED.

### Divisibility formulation

Let G be the set of lcms of all unary, pair, or budget witnesses above.
Then, exactly,

\[
\{u\ {\rm odd}:u\ {\rm bad}\}
 =\bigcup_{g\in G}\{u\ {\rm odd}:g\mid u\}.           \tag{9}
\]

This set is upward closed for odd divisibility. There is a uniquely
defined divisibility-minimal antichain of generators, because every
individual positive integer has finitely many divisors. Neither
Theorem 3 nor this observation makes the global generator set finite.

For a given u, complete factorization and closure expansion are finite
procedures, and a certificate can be extracted without an a priori
uniform height limit. In practice a negative certificate often needs
only a few certified factors and paths; it need not factor the rest
of the enormous source.

### Two small sharp controls

At b=2, Q_3=13 has closure {13,7}, and Q_5=205=5*41 has closure
{41,3,7}. Both packets are internally admissible, but they intersect
at 7. Thus all a=30t with t odd are excluded by

\[
7\mid13+1,\quad7\mid41+1,\quad
13,41\mid2^{30t}+1.                                \tag{10}
\]

The smaller full sources a=6 and a=10 are individually
ordinary-admissible. A one-packet internal test does not detect their
joint conflict.

For the budget B=1 at b=2,u=5, the compatible packets Q_1=5 and
Q_5=205 have weights one and one. Each one separately meets B, but
together they give X=2. This shows why the direct 5 term and more
than one packet can be necessary in a budget certificate. We make no
claim that B+1 is attained for every B by actual binary packets.

## 5. Order triggers and finite old-forest exclusions

For an odd prime p, let ord_p(2) denote multiplicative order. If this
order is even, define

\[
n(p)=\operatorname{ord}_p(2)/2.
\]

The elementary order criterion is

\[
p\mid2^a+1
\iff n(p)\mid a\ \hbox{and}\ a/n(p)\ \hbox{is odd}.  \tag{11}
\]

If the order is odd there is no such a. To prove (11), -1 is the
unique element of order two in the nonzero residue field modulo p;
the relevant powers are the odd multiples of half the order.

For a fixed dyadic layer b, only primes with n(p)=b delta(p), delta(p)
odd, can be source primes. Such a prime is activated precisely by
delta(p)|u. Notice p does not divide n(p), since 2n(p) divides p-1.

Consequently an internally bad root p is excluded at every odd
multiple of delta(p); two incompatible root closures p,r are jointly
excluded at the odd multiples of lcm(delta(p),delta(r)). A root
closure meeting F gives another single-root trigger. These are
root-level certificates underlying the packet statements.

### Source multiplicity and exact order in a legal host

For an odd prime p dividing x+1 and positive odd t, the elementary
lifting identity is

\[
v_p(x^t+1)=v_p(x+1)+v_p(t).                        \tag{12}
\]

For completeness, when p does not divide t, expanding
x=-1+p^s z shows the first nonzero term has valuation s. Raising
x to the p-th power increases this valuation by exactly one:
in the binomial expansion the first term has valuation s+1 and all
remaining terms have greater valuation for odd p. Iterating over the
p-part of t proves (12).

Applying (12) with x=2^n(p) shows that a source with ordinary
capacity one must satisfy

\[
v_p(2^{n(p)}+1)=1,\qquad p\nmid a/n(p).             \tag{13}
\]

Since p does not divide n(p), the second condition is p not dividing
a. The direct-source square obstruction is therefore not optional.

There is also a useful packet valuation formula. Write n(p)=b delta,
with delta odd. Among odd d the p-adic contributions to Q_d are

\[
v_p(Q_d)=
\begin{cases}
v_p(2^{b\delta}+1),&d=\delta,\\
1,&d=\delta p^j,\ j\ge1,\\
0,&\text{otherwise}.
\end{cases}                                       \tag{14}
\]

One way to verify (14) without a primitive-divisor theorem is to sum
its proposed right side over d|u. The result is zero if delta does not
divide u, and otherwise equals
v_p(2^(b delta)+1)+v_p(u/delta), precisely (11)-(12).
The divisor-sum identity (6) determines the individual terms
uniquely by induction on d.

For ordinary p in an admissible full host, a packet at
d=delta p^j with j>=1 would activate the lower packet delta as well,
oversupplying p. Thus each ordinary root in Q_d has n(p)=bd and
occurs once. For the exceptional prime 5, repetitions are allowed:
v_5(Q_d)=1 exactly when b=2 and d is a power of 5, including d=1,
and zero otherwise. In particular

\[
v_5(2^{bu}+1)=
\begin{cases}
1+v_5(u),&b=2,\\
0,&b\ne2.
\end{cases}                                       \tag{15}
\]

The source-index and exact-order consequences agree with the prior
source-order and charged-order reports. Formula (14) makes explicit
why raw packet candidates and admissible full hosts must be
distinguished.

### Theorem 4: exclusions inherited from a fixed old forest

Let a_0=bu_0 have an ordinary-admissible source with roots R_0 and
closure C_0, and let a=a_0 t with t positive odd.

For a source at a to be ordinary-admissible, the following are
necessary:

1. For each p in R_0, p must not divide t.
2. For each internal q in C_0 minus R_0 whose n(q) exists and has
   dyadic part b, put
   \[
   \rho_q=n(q)/\gcd(n(q),a_0).
   \]
   Then rho_q must not divide t.

Here rho_q is an odd integer greater than one. If compatibility with
a fixed background F disjoint from C_0 is also required, every q in F
with matching dyadic part gives the same necessary exclusion
rho_q not dividing t.

**Proof.** The old source divides the new one because t is odd.
Equation (12) raises the direct multiplicity of an old ordinary root
p whenever p divides t, proving the first condition.

An old internal q retains its old ordinary parent. By (11), it also
becomes a direct source root exactly when n(q) divides a_0 t,
equivalently rho_q divides t. This supplies it twice. Since the
source at a_0 was admissible, q was not already a source root, so
rho_q>1. The matching dyadic parts make rho_q odd. The same argument
applies to a fixed supplier in F. QED.

In a prime-power extension t=ell^j, with ell an odd prime and j>=0,
any rho_q=ell^s excludes all
j>=s, and any old root p=ell excludes j>=1. A rho_q with more than
one distinct prime factor does not itself exclude a pure ell-power
extension. None of these old-forest tests is claimed sufficient.

If the old transfer is X_0 and the extension is ordinary-admissible,
the exact relative budget identity is

\[
X(a)=X_0+\mathbf{1}_{b=2}v_5(t)
       +\sum_{p\in C(2^a+1)\setminus C_0}v_5(p+1). \tag{15a}
\]

This follows from (12), (15), and persistence of the old rows.
In particular b=2 and X(a)<=B require v_5(t)<=B-X_0.
For b other than 2 this direct-source increment is zero.

A concrete local promotion witness is
5449+1=2*5^2*109, n(5449)=454, and n(109)=18.
For a=454*3^j, the root 5449 is present for every j>=0, while 109
also becomes a source root exactly when j>=2. Therefore every such
j>=2 is excluded by the direct-source/row double supply of 109.
The common trigger is lcm(454,18)=4086, and all its odd multiples
are excluded. Primality, orders, and the row are checked separately.
This does not assert that the entire source at a=454 or a=1362 is
admissible.

## 6. What no finite list of these triggers can accomplish

### Theorem 5: survival through a fixed finite divisibility sieve

Let G_0 be a finite set of positive odd integers and let u_0 be odd
with g not dividing u_0 for all g in G_0. For every odd prime ell
coprime to every element of G_0,

\[
g\nmid u_0\ell\quad\hbox{for every }g\in G_0.        \tag{16}
\]

In particular arbitrarily large prime extensions of u_0 pass the
same finite list.

**Proof.** If g divides u_0 ell and gcd(g,ell)=1, then g divides u_0,
contrary to the hypothesis. Only finitely many primes divide the
fixed list, and there are infinitely many primes. QED.

The conclusion concerns tests represented by this finite list. It
does not say those extensions have admissible sources, meet the
budget, or solve (1).

One can simultaneously preserve any finite system of congruences on
a. If its moduli divide M, choose ell=1 modulo M and sufficiently
large. Dirichlet's theorem supplies infinitely many such primes,
because gcd(1,M)=1; then a_0 ell=a_0 modulo M. For the a-congruences
in the exact archived H2 a sufficient M is

\[
M=\operatorname{lcm}(6,10,14,2^{33})=105\cdot2^{33}. \tag{17}
\]

The restrictions on e are unchanged if e is held fixed. This is a
conditional preservation statement about the listed numeric filters,
not construction of new H2 solutions. The only analytic theorem in
this optional congruence strengthening is Dirichlet; see Sutherland,
MIT 18.785, Lecture 18, Theorem 18.1.

### Theorem 6: a new obstruction must reach a moving root

Suppose the source at a_0=bu_0 is admissible, avoids F, and has
X_0<=B. Let ell be an odd prime such that ell does not divide u_0,
ell>5, and ell is larger than every ordinary source root at a_0.
Set a=a_0 ell.

All old source prime multiplicities, including that of 5, remain
unchanged. At least one new ordinary source prime occurs, and every
new ordinary source prime p satisfies

\[
\ell\mid n(p)/b,\qquad p\ge2b\ell+1.                \tag{18}
\]

If the new source fails ordinary compatibility or the budget, every
such failure has a certificate involving at least one of these new
source roots. Thus the requisite root labels cannot remain in any
fixed finite set as ell tends to infinity.

**Proof.** For every old source prime r, r differs from ell, and (12)
preserves its valuation. Formula (15) and ell!=5 preserve the 5-adic
valuation, including when it is zero. The quotient
(2^(a_0 ell)+1)/(2^a_0+1) is an odd integer greater than one. It is
coprime to every old source prime and to 5, so it has a new ordinary
prime divisor.

For a new root p, (11) gives n(p)|a_0 ell, with dyadic part b, but
n(p) does not divide a_0. Since ell does not divide u_0, ell must
divide n(p)/b. The relation 2n(p)|p-1 gives (18).

The old roots, their descendant rows, and the fixed background have
not changed. They were compatible and within budget. A fresh
ordinary oversupply must therefore use a new source contribution or
a row forced by a new source root. If ordinary capacity still holds,
the direct 5 contribution and old row charges remain the same, so
any budget increase is also supplied by new-root components. QED.

The lower bound (18) is on new **source roots**, not on all their
descendants. A large new root can return to a small old vertex and
be rejected there. Proving that this happens uniformly is a possible
way forward; the theorem does not rule it out.

For distinct sufficiently large primes ell, the new root sets are
disjoint: their source indices cannot divide both a_0 ell_1 and
a_0 ell_2 without dividing a_0. Their descendant sets may intersect.
If they do, their joint lcm extension is forbidden, but neither
individual extension is thereby excluded. This is the prior
cross-host attribution/antichain boundary, not a proof that infinitely
many compatible sources exist.

## 7. A retained large local path and a stronger necessary budget

The preceding report left the isolated prime path

\[
199\longrightarrow6520831\longrightarrow13041661
\]

unresolved at the complete-source level. Its exact minimal source
exponent is

\[
a_*=2173610=2\cdot5\cdot217361,
\quad \operatorname{ord}_{13041661}(2)=4347220.     \tag{19}
\]

The current modular and order checks confirm these data. Since
10 divides a_* with odd quotient, the same source also contains 41,
whose descendants are 3 and 7. The two known complete subtrees are
disjoint. Their combined abundance is exactly

\[
F_{\rm known}
=\frac{64}{41}\frac{13107200}{13041661}
=\frac{838860800}{534708101}>1.5688.                \tag{20}
\]

The direct source has v_5=2 and the vertex 199 contributes another
two; thus any actual completion has X>=4. In an exact E solution,
the prior charge identities give

\[
(1+2^{-a})F(D_2)=\frac{5^X}{2^{Y}},
\qquad Y=\lfloor\log_2(5^X)\rfloor.                \tag{21}
\]

Here F(S)=product over p in S of (p+1)/p. To see the identity,
cancel all ordinary supplies within the binary forest and put
Y=a-sum over D_2 of v_2(p+1). The other source has
v_2(5^e+1)=1 and gives
(1+5^(-e))F(D_5)=2^(Y+1)/5^X. Both source abundance products exceed
one, so 2^Y<5^X<2^(Y+1), proving the stated value of Y.

Since D_2 includes the two known subtrees, (20)-(21) imply the
strict necessary filter

\[
\frac{5^X}{2^{\lfloor\log_2(5^X)\rfloor}}
>\frac{838860800}{534708101}.                      \tag{22}
\]

At X=4 the left side is 625/512 and at X=5 it is 3125/2048;
both are smaller even than 64/41. Together with X>=4 this strengthens
the necessary lower bound to **X>=6**. The exact phase test (22)
also excludes further individual values without bounding X above.

There is also a short no-carry consequence. Let R_2(X) be the maximum
number of positive parts x_i of X such that
sum floor(log_2(5^(x_i)))=floor(log_2(5^X)).
Directly,

\[
F_{\rm known}-25/16=54070275/8555329616>0.
\]

Thus (22) gives
1<5^(X-2)/2^(Y-4)=(16/25)(5^X/2^Y)<32/25<2.
As X>=4, the positive partition (1,1,X-2) is available and has no
carry: its floor sum is 2+2+(Y-4)=Y. Therefore **R_2(X)>=3**.
This conclusion uses the actual known subtree abundance and does
not need any of H2's extra congruence or lower-bound assumptions.

These are restrictions on completion to the general identity E.
They are not an improvement to the prior H2 lower bound on X:
the archived divisor-chain-cap report already records X>=20 from
earlier checks, not rerun here. That report also proves that an H2
solution with a=2s and R_2(X)=2 must have gcd(s,165)=1, already
excluding that capacity class here because 5 divides a_*/2.
Those stronger prior restrictions are retained.

This argument works for every a=a_* t with t odd: the known roots
and their rows persist; additional direct multiplicity may itself
exclude some t. We are not asserting that every such a is source
admissible.

A finite scan of possible new factors below the stated bound in
SOURCE_PROBE.md found no additional one. It does not give complete
factorization or source admissibility. The full source at a_* is
still UNCHECKED, and this path is not an E or H2 witness.

## 8. Verification and scope

The primary checker constructs intrinsic closures and counts actual
distinct row suppliers, independently of the companion checker's
implementation. For 1<=a<=60, all dyadic layers are covered; raw
packet values are also compared with SymPy cyclotomic polynomials.
It checks arbitrary packet subsets, full divisor families, admissible
five-source backgrounds, budget witnesses, their odd-multiple
inheritance, exact root orders in legal hosts, and modular prime
extensions. All factored integers in this primary checker are below
2^64; integer arithmetic and explicit prime checks are used.

The known exact E controls (a,e)=(2,1),(6,1),(18,4) give
N=60,87360,146361946186458562560000. Their e values lie outside H2.
The primary test range is chosen for verification, not as a conjectural
bound on any exponent.

The independent mathematical review, independent finite checks, and
large-path partial source probe are saved separately, with exact
counts and hashes in their JSON records and verification.json.
No new Lean compilation, kernel check, or official acceptance is
claimed.

Established here: the exact complete packet criterion, certificate
support bound, inherited old-forest exclusions, finite-sieve boundary,
moving-root necessity, and the strengthened necessary budget for the
retained local path.

Not established: a bound on the indices of all necessary obstruction
packets; exclusion of all sufficiently large prime extensions;
fixed-X binary finiteness; unbounded-X control; an upper bound for a
under the exact H2 assumptions; or Erdős #1052.

## References and precedence

1. S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*,
   Fibonacci Quarterly 27 (1989), 317-322, especially pp.317-318.
   https://www.fq.math.ca/Scanned/27-4/graham.pdf
2. Jennifer DeBoer, *Non-Existence of Certain Unitary Perfect Numbers*,
   Pi Mu Epsilon Journal 9(9), Fall 1993, 601-606.
   https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf
   This already classifies 2^m*3^2*s with odd squarefree s coprime to 3;
   it is not a classification of arbitrary 5^e.
3. Mason Hargrave, *Unitary perfect numbers with nearly squarefree odd
   part: Lean-verified results (Erdős Problem 1052)*, paper v2 / bundle
   v6, Zenodo 24734755 (2026-12-02).
   https://doi.org/10.5281/zenodo.24734755
   Fixed-w five-side enumeration, compactness, source-root limits and
   prime-chain results are retained prior work; the arbitrary-5^e
   frontier is open there. Author-reported Lean results were not
   independently rebuilt here.
4. Andrew V. Sutherland, MIT 18.785, Fall 2018, Lecture 18,
   Theorem 18.1 (Dirichlet's theorem).
   https://math.mit.edu/classes/18.785/2018fa/LectureNotes18.pdf
5. Prior repository sources and immutable blob identifiers:
   HISTORY_AUDIT.md and history-manifest.json. In particular the
   source-order, source-free-prefix, leaf-packet-attribution,
   charged-order-quadratic, low-transfer-cone and stable-source-core
   results are credited, not superseded by the elementary reformulation.
6. Exact public general problem statement:
   https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean
   Viewed 2026-12-06 JST; the general finiteness statement remains
   marked research open. The archived subgoal targeted here is copied
   in TARGET_H2.txt.
