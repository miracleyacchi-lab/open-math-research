# Independent review: moving prime roots, exact layer costs, and finite collision alphabets

2026-12-07 JST. Working mathematical review for the continuation after
`odd-source-obstructions-20261206`. No repository publication is performed
by this review. The final, more general local quotient theorem is in §11;
the fixed-phase and root-layer statements preceding it are retained as
audited refinements and context. M means a proof in ordinary mathematics;
C means the finite
checks saved separately; OPEN means no asserted general finiteness result.

## 1. Definitions and source assumptions

An ordinary prime is a prime other than 2 or 5. For an odd positive integer
T, C(T) is the set obtained by taking all ordinary prime divisors of T and
then repeatedly adjoining the ordinary prime divisors of p+1. A label is
included once. Ordinary admissibility means

    v_q(T) + sum_{p in C(T)} v_q(p+1) = 1

for every q in C(T). This counts multiplicities as well as different rows.
For such a source, C(T) is a complete downward forest, with root set the
ordinary prime divisors of T and a unique parent for every nonroot.

For a vertex set A write

    F(A) = product_{p in A} (p+1)/p,
    H(A) = sum_{p in A} v_2(p+1),
    W(A) = sum_{p in A} v_5(p+1).

The exact target is

    (2^a+1)(5^e+1) product_{p in P}(p+1)
      = 2^(a+1) 5^e product_{p in P} p,

with a,e >= 1 and P a finite set of distinct ordinary primes. Its binary
forest D2 and five-side forest D5 are complete and disjoint. Put

    X = v_5(2^a+1) + W(D2),
    Y = H(D5) = floor(log_2(5^X)),
    T_X = 5^X / 2^Y.

Then X >= 1, 1 < T_X < 2, H(D2)=a-Y, and

    F(D2) = T_X / (1+2^(-a)).                         (1)

These are inherited exact-source facts, not new conclusions of this note.
In particular, an ordinary-admissible binary source by itself is not an
exact solution of the target equation.

Fix a0=b*u0, where b=2^v_2(a0) and u0 is odd. Let S0=2^a0+1 have an
ordinary-admissible source. Its closure, ordinary root product, and charges
are C0, R0, H0=H(C0), W0=W(C0), c0=v_5(S0), and X0=c0+W0. Thus

    S0=5^c0 R0,          F0:=F(C0)=2^H0 5^W0/R0.      (2)

For prime extensions below, ell is an odd prime, ell>5, ell does not
divide u0, and ell is larger than every ordinary root of S0. Set

    a=a0*ell,       Q=(2^a+1)/(2^a0+1).

The previous moving-root theorem proves that Q is coprime to S0 and to 5,
Q>1, and every prime p dividing Q satisfies

    p=1 mod (2b*ell),          p >= 2b*ell+1.           (3)

This uses the exact source order, not merely a local p+1 tree. In detail,
n(p)=ord_p(2)/2 has dyadic part b, divides a0*ell, and does not divide a0.
Therefore ell divides n(p)/b and 2b*ell divides p-1. If the extension is
ordinary-admissible, Q is squarefree and C(Q) is a complete forest disjoint
from C0. None of the bounds below assumes that this holds for every ell.

## 2. Distinct arithmetic-progression roots: elementary bound

Here is a general elementary lemma. Let p_1<...<p_r be distinct integers
greater than 1, all congruent to 1 modulo an integer D>=2, with
product p_i <= Q. If r>=1, then

    p_i >= Di+1,
    product_{i=1}^r (Di+1) <= Q,
    D^r r! < Q,
    r <= log Q / log(D+1),
    sum_i 1/p_i <= sum_{i=1}^r 1/(Di+1) < H_r/D
                 <= (1+log r)/D.                    (4)

The inequalities follow respectively by ordering the distinct positive
progression indices, multiplying, and summing. For r=0 the reciprocal sum
is zero and statements involving log r are simply omitted.

For the source quotient, putting x=2^a0 gives

    Q=(x^ell+1)/(x+1) < x^(ell-1),

because x^ell+1 < x^ell+x^(ell-1). Thus, at fixed a0 and b,

    sum_{p|Q} 1/p = O(log ell/(b*ell)),
    F({p:p|Q}) = 1 + O(log ell/(b*ell)).               (5)

The product over distinct prime factors is at most Q even if Q is not
squarefree. This proof needs neither a bound on X nor ordinary
admissibility of the extension. It improves the elementary estimate which
uses only the smallest root and the number of roots. It does not improve
every previously proved fixed-X forest-tail bound.

There are useful but inherited congruence refinements under ordinary
admissibility. If a0 is odd, 3 is already a direct old source root, so no
new ordinary row can be 2 modulo 3. If a0 is even, Q=1 modulo 3, and at
most one ordinary row can be 2 modulo 3 by capacity at 3. Since Q is now
squarefree, its prime product is 1 modulo 3 and it has no factor 3, so
there are no new roots 2 modulo 3. In both cases all new roots are
1 modulo 3. Consequently D may be replaced by 6b*ell in (4).

If v_2(a0)>=2, the known quadratic-residue supplement gives
ord_p(2) | (p-1)/2: p=1 modulo 8, so 2 is a quadratic residue modulo p.
Thus 4b*ell divides p-1, and in an admissible extension one may use
D=12b*ell. The mod-3 and quadratic ingredients are prior source lemmas;
they are not claimed as discoveries here.

## 3. Optional classical sieve strengthening

This section uses the classical Brun--Titchmarsh inequality

    pi(x;D,1) <= 2x/(phi(D)*log(x/D)),       x>D.       (6)

For the same set of distinct primes and any Z>=2D, split at 2D and Z.
There is at most one prime 1 modulo D in (D,2D], namely D+1. Partial
summation and (6) give

    sum_{2D<p<=Z, p=1 mod D} 1/p
      <= (2/phi(D)) *
         [1/log(Z/D) + log(log(Z/D)/log 2)].

For p>Z, monotonicity of x log x gives
1/p <= log p/(Z log Z). Hence

    sum_{p in roots} 1/p
      <= 1/(D+1)
         + (2/phi(D))*[1/log(Z/D)+log(log(Z/D)/log 2)]
         + log Q/(Z log Z).                          (7)

Taking Z=D^2 is valid for every D>=2. With D=2b*ell,
phi(D)=b*(ell-1), and log Q<a0*(ell-1)*log 2, this proves

    sum_{p|Q} 1/p = O_{a0,b}(log log ell/(b*ell)).      (8)

As usual the assertion is asymptotic; an expression such as log log ell
is not used as a positive numerical bound at small ell. Formula (7), or
the minimum with (4), is the explicit bound. The argument remains about
true roots only and contains no claim concerning the sum over C(Q).

Source verification: Montgomery--Vaughan, *The large sieve*, Mathematika
20 (1973), 119--134, DOI 10.1112/S0025579300004708; publisher metadata
checked. The author-linked original PDF returned 404, so its full text
was not read in this continuation. The precise constant-2 inequality was
checked on page 1 of Kevin Ford's primary research paper, *An explicit
sieve bound and small values of sigma(phi(m))*, Periodica Mathematica
Hungarica 43 (2001), 15--29, author PDF:
https://www.ford126.web.illinois.edu/wwwpapers/sigphi.pdf .
Ford's own publication list confirms this bibliographic year and pages:
https://www.ford126.web.illinois.edu/papers-ann.html .
Ford's reference list gives 119--135 for the older paper; the original
publisher's 119--134 is used here. No broad new literature-priority claim
is based on this optional application of a classical sieve estimate.

## 4. Exact root-layer and arbitrary ancestor-cut laws

Let S=2^a+1 be ordinary-admissible, let R be its ordinary root set, let
c=v_5(S), and let J be the product of all ordinary children directly
below roots. Ordinary supply makes these children distinct. For all a,

    J = (2^a+1) F(R) / (2^H(R) 5^(c+W(R))).          (9)

For even a, every source root is 1 modulo 4, so H(R)=r:=|R|. If the
total binary transfer is at most K, then c+W(R)<=K and

    log_2 J > a-r-K log_2 5.                         (10)

The strict inequality remains valid when R is empty: the positive source
correction log_2(1+2^-a) supplies strictness. Formula (9) is obtained by
multiplying the root rows and using product R=(2^a+1)/5^c.
For odd a the known source restriction H(R)<=2r gives the safe variant
log_2 J>a-2r-K log_2 5.

In an exact E solution, the remaining dyadic charge is exactly

    H(D2 minus R) = a-Y-H(R),

and for even a it equals a-Y-r. Substituting any previously proved root
count r=O_K(sqrt(a/log a)) shows that almost all of the dyadic charge lies
strictly below the true roots and that J grows as
2^(a-O_K(sqrt(a/log a))). This is a consequence of earlier layer
identities and the later root-count bound; it is not an independent new
source conservation law.

More generally, let A be ancestor-closed in D2: if it contains a vertex,
it contains every ordinary ancestor up to its true source root. Define
its remaining frontier as the old roots not in A together with children
of vertices of A which are not in A. Then

    product frontier
      = (2^a+1) F(A) / (2^H(A) 5^(c+W(A))).           (11)

Every root or internal ordinary factor cancels once, proving (11).
This includes A empty, A equal to all roots, and A=D2. It is the earlier
ancestor-cut cancellation identity in this notation.

The restriction h=1 used in (10) holds for TRUE binary source roots when
a is even. It need not hold at the frontier after one row has been
removed. Thus (10) cannot be iterated unchanged through a fixed number
of levels. A large product J also need not be a large reciprocal mass.

## 5. Necessary resources on a path to a moving source root

Let q=p_0<p_1<...<p_d be an actual ordinary path ending at a new true
binary source root, numbered upward. Write

    p_i = M_i p_(i-1)-1,
    M_i = 2^h_i 5^w_i J_i >=2,

where J_i is the product of immediate ordinary siblings of p_(i-1).
For d>=1 put A_j=product_{i<=j} M_i. Exact expansion gives

    p_d/A_d = q - sum_{j=1}^d 1/A_j,
    (q-1)A_d < p_d < q A_d.                          (12)

Indeed A_j>=2^j and the displayed sum is positive and less than one.
Let H=sum h_i, W=sum w_i, J=product J_i. If W<=K and p_d>=D+1,

    2^H J > (D+1)/(q 5^K).                          (13)

The top h_d is at most 2 for every binary source root, and is 1 when a
is even. Consequently bounded q,K,J and bounded path length d>=2 force
an internal h_i, i<d, to grow at least logarithmically with D. A path of
length one with bounded q,K,J cannot reach arbitrarily large D.
Equation (13) does not upper-bound any h_i, the sibling product J, or d.
It is the prior path multiplier identity combined with the new-root
lower bound, not a control of the odd order by itself.

There is also an elementary forest-wide resource dichotomy. Let L0 be
the number of pure leaves and L the number of all leaves in an actual
binary forest. A pure leaf is 2^h-1 with h>=2, and different pure leaves
have different h. Every charged leaf consumes at least one unit of
ordinary five charge. Therefore

    L0(L0+3)/2 <= H(D2)=a-Y,
    L <= floor((sqrt(9+8(a-Y))-3)/2) + X.             (14)

This deliberately weaker elementary bound avoids importing a prime
counting estimate. The existing sharper leaf budget may be substituted
when its precise statement is used. If the maximum root-to-leaf edge
depth is d>=1, each level has at most L vertices; the proper internal
part has at most dL vertices. If hmax is its maximum row valuation, then

    d*hmax >= (a-Y)/L - 2,                           (15)

and 2 can be replaced by 1 for even a. Empty proper parts are handled
separately: then H(D2)<=2L (<=L for even a). Thus bounded depth and X
force an unbounded internal row valuation as a tends to infinity, at
least on the scale sqrt(a). This is a lower bound on a necessary
resource, not an upper bound on a. No bounded-depth finiteness theorem
is inferred.

## 6. Finite low-prime and low-leaf alphabets, with rational constants

Suppose an extension a=a0*t is an actual E solution, where t>1 is odd.
No roughness assumption is needed here. Because S0 divides 2^a+1,
ordinary admissibility and the general factor lemma make C0 a union of
complete root components in D2. The new forest C(Q_t), where
Q_t=(2^(a0*t)+1)/S0, is complete and disjoint from C0. Old ordinary source
valuations must stay one; the 5-adic valuation may increase. Precisely,

    W(C(Q_t)) = X-X0-v_5(Q_t) <= X-X0.              (16a)

When t is coprime to 5 the last valuation is zero. If a fixed five-side
forest is also imposed, the new forest avoids that background too.

First fix the phase X and put R=T_X/F0. Every such actual extension has

    R>1,          F(C(Q_t))=R/(1+2^-a).               (16)

The strict inequality follows from F(D2)>=F0 and (1). Also T_X cannot
equal F0: when R0>1 the ordinary root product R0 is exactly the reduced
denominator of F0 in (2), whereas T_X has only a power-of-2 denominator;
when R0=1, C0 is empty and F0=1<T_X.

Let R=A/B in positive integers A>B. Put

    eta=(A-B)/(4A),
    L=2A/(A+B),
    S=(3A+B)/(2(A+B)) > 1.                           (17)

Choose a threshold a* with 2^a*(A-B)>=2B, and an integer m>=1 with

    U_Bnew(m):=2(pi(m)+Bnew+2)/2^m <= eta,            (18)

where Bnew is an upper bound for X-X0. Set M=2^m. The notation Bnew is
a charge bound and is unrelated to the denominator B in (17).

The inherited high-vertex tail theorem applies to ALL labels of the
complete new forest, including internal vertices:

    sum_{p in C(Q_t), p>M} 1/p <= U_Bnew(m).

Its proof partitions the forest into paths starting at smooth leaves.
One path contributes at most 2/M. There are at most Bnew charged
leaves and pi(m) pure Mersenne leaves below M, while the larger pure
leaves together contribute at most 4/M. This proves (18)'s majorant.
It is not a root-only estimate.

For a finite collection of positive x_i with sum x_i<=u<1, expansion
of the product gives product(1+x_i)<=1/(1-u). Hence the high-label
part of the new forest has abundance at most 1/(1-eta). If a>=a*,
(16) gives F(new)>=L, and therefore

    F(new intersect [1,M]) >= L(1-eta)=S>1.           (19)

In particular a low new vertex exists. Every ordinary descendant of a
new vertex is also in the new forest. Following children down from that
vertex produces an actual new LEAF <=M. Thus the required finite
alphabet can be chosen to consist of smooth leaves, not all primes.

For an integer Bnew>=0 define

    LeafAlphabet = { ordinary prime q<=2^m:
                       q+1=2^h 5^w, h>=1, 0<=w<=Bnew }
                   minus C0 (and minus a fixed five-side background).

Its cardinality is at most

    pi(m) + sum_{w=1}^Bnew max(0, floor(log_2((2^m+1)/5^w)))
       <= pi(m)+Bnew*m.                             (20)

The positive part is ESSENTIAL: for example m=20,w=9 gives a negative
floor, even though w<=floor((m-1)/2). It is equally valid to truncate the
sum at w<=floor(log_5((2^m+1)/2)). These logarithmic floors are computed
by exact integer comparisons, not by floating-point logs.

A useful universal bound, valid for m>=2, is

    |LeafAlphabet| <= pi(m)+floor((m-2)^2/4).          (21)

Indeed q is odd and q<=2^m, so q+1<=2^m. For a mixed leaf w>=1,
2^h5^w>2^(h+2w), so h+2w<=m-1. Counting positive h,w with that inequality
gives floor((m-2)^2/4). For m=1 the alphabet is empty. The looser
pi(m)+floor((m-1)^2/4) is also safe.

## 7. Uniformity over X<=K and an explicit polynomial alphabet

Let K>=0 be an integer and let Bnew=K-X0. If Bnew<0, no such extension
exists. Otherwise enumerate the finite phases

    X in {max(1,X0),...,K},       T_X/F0>1.

If this set is empty, no actual extension under this budget exists.
If nonempty, let Rmin be the smallest of its ratios. Use Rmin in
(17)--(19) and Bnew in the tail. This makes a*, m and both alphabets
uniform over every actual extension with X<=K. Y_X is computed exactly
as bitlength(5^X)-1.

There is also a coarser formula needing no minimization. Put

    G=H0+floor(log_2(5^K)),         Delta=2^(-G).

For an eligible phase X>=X0>=W0, equation (2) gives

    R_X=5^(X-W0) R0 / 2^(Y_X+H0).

Its numerator is an integer, and R_X>1. Thus

    R_X-1 >= 2^(-(Y_X+H0)) >= Delta.                 (22)

Use R*=1+Delta in place of Rmin. It is enough to take

    a*=G+1,           m=2(G+Bnew+4).                 (23)

In fact pi(m)<=m and

    2(m+Bnew+2) <= 2^(m-G-3),

so U_Bnew(m)<=2^(-G-3)<=Delta/(4(1+Delta)). For completeness, write
n=G+2Bnew>=0. The required integer inequality is
4G+6Bnew+20 <= 2^(n+5), which follows from 2^n>=n+1.

Since an eligible phase implies F0<2, (2) gives H0<=a0+1.
Also floor(log_2(5^K))<=3K. Consequently

    m <= 2a0+8K+10.

Using pi(m)<=m and (21), with the even integer m in (23), gives

    |LeafAlphabet| <= m^2/4+1 <= (a0+4K+5)^2+1.       (24)

This is an explicit polynomial bound for the collision alphabet and
for pairwise compatible subfamilies described next. It is NOT a bound
on the total number of prime extensions or exact solutions.

## 8. Collision certificates, compatible packing, and graph bounds

For any pair of qualifying odd extensions t1,t2 with gcd(t1,t2)=1,
the old and new source quotients satisfy

    gcd(2^(a0*t1)+1, 2^(a0*t2)+1)=S0,
    gcd(Q_t1,Q_t2)=1,
    Q_t1 Q_t2 | 2^(a0*t1*t2)+1.                    (25)

The first equality is the usual odd-quotient binary gcd identity. For
the second, old ordinary valuations stay one by admissibility. A common
factor 5 in the two quotients is also impossible: it would require both
odd t_i to be divisible by 5, by LTE when the base source contains 5;
if the base does not contain 5, neither odd extension introduces it.
The prior
general factor lemma says that ordinary admissibility of a product
forces the individual complete closures to be disjoint. Therefore,
if the two new forests share a leaf from the finite alphabet, their
joint source at a0*t1*t2 is ordinary-INadmissible.

The common leaf is an intersection certificate; it need not itself be
the oversupplied label. To locate an actual double supply, take the
largest common vertex, as in the factor lemma. Its two suppliers are
different unless they would give a larger common vertex.

For prime extensions with 2b*ell+1>M, every new root exceeds M, so the
low leaf is an internal vertex of the full binary forest. The same
internality statement holds for sufficiently rough odd extensions:
exclude prime factors of a0, S0 and 5 and require
2b*P^-(t_i)+1>M. Roughness is ONLY an optional way to make the witness
internal. The low-leaf hit, bounded-phase thresholds, and packing below
apply to arbitrary odd extensions satisfying their stated hypotheses.

For the graph conclusions fix a family of pairwise coprime odd t_i.
Choose, for example, the smallest alphabet leaf in each new forest.
Every color class is a clique in the graph whose edges are
ordinary-inadmissible joint sources. In particular any family whose
new closures are pairwise disjoint has size at most |LeafAlphabet|;
pairwise admissible JOINT sources imply this disjointness. The converse
need not hold because the joint exponent can introduce additional
packets absent from both smaller sources.

There is a second, sometimes stronger, bound. Let H be all ordinary
primes <=M outside C0 (and any fixed background). By (19), each new
forest has low-prime abundance at least S. For n pairwise disjoint
new closures their low subsets are disjoint, so

    S^n <= F(H).                                     (26)

This can be tested using rational powers without logarithms. Define
N as the smaller of |LeafAlphabet| and the largest integer n>=0 such
that S^n<=F(H). Then every pairwise compatible subfamily has size at
most N. If N=0 there are no qualifying extensions.

For any n qualifying extensions, form their incompatible-joint-source
graph. Its independence number is at most N. If N>=1 and it has E
edges, then

    E >= n(n-N)/(2N).                                (27)

Here is a proof requiring no imported graph theorem. In a uniformly
random ordering, select vertices preceding all their neighbors. They
form an independent set and their expected number is sum_v 1/(d_v+1).
Cauchy--Schwarz bounds this sum below by n^2/(2E+n). Combining with
the upper bound N proves (27); integer edge counts may be rounded up.
The estimate is vacuous when n<=N, as it should be.

These statements quantify unavoidable incompatibility. An infinite
clique of individually admissible sources is consistent with them.
They do not prove finiteness of the entire extension family.

## 9. Provenance and unresolved step

The root-order and general factor lemmas are from the completed
`odd-source-obstructions-20261206` report. The exact p+1 path identity
and source top-row restriction are from
`source-path-dyadic-valuation-20261206`. The root-layer conservation is
already present in `two-source-cap-20261203`; its combination with the
later root-count estimate gives (10)'s near-full exponential form.

The ALL-label tail used in (18) is §2 of
`shared-frontier-ray-gap-20261205/PROOF.md`, blob
`79cbb39d346803f074777d37a10275bf7c46b122`. It was read in full and saved
locally as `prime_escape_uniform_tail_original.md`. Its later sections
already prove repeated internal subtrees after stable-core extraction.
The present finite-alphabet formulation supplies direct rational
thresholds for a fixed old source, a bounded-phase version, a smooth
leaf count, and compatible-family packing. It is not the first proof
that residual forests must revisit bounded labels.

The missing global implication remains unchanged: actual solutions at
different prime or coprime extensions are not known to coexist in one
ordinary-admissible joint source. No such coexistence assumption is
silently inserted. Nor does the vanishing root mass in (5) or (8)
imply vanishing abundance of the complete new forest.

## 10. Finite independent checks

The standalone `prime_escape_independent.py` checks the exact arithmetic
and finite source/forest controls and writes
`prime_escape_independent.json`. It does not import another report's
checker. Its finite scopes and numerical-only checks are declared in
that output. No finite test is presented as a proof of the universal
lemmas, and no H2 solution or infinite admissible family is constructed.

Final counts and verdict are appended after the saved run.

## 11. Final local quotient theorem: no global abundance assumption

This is the final form independently requested by the parent. It does
not need an exact E solution, a full ordinary-admissible binary source,
an ordinary-admissible base source, or F(new)<2. Those stronger hypotheses
are relevant only when applying it to actual solutions. Fix any integer
a0>=1, put Q0=2^a0+1, and let t>1 be odd. Set a=a0*t and

    Q_t=(2^a+1)/Q0.

Assume ONLY that Q_t is ordinary-admissible and

    w(Q_t)=v_5(Q_t)+W(C(Q_t))=:B_t <= B,

where B>=0 is an integer. Let F_t=F(C(Q_t)), H_t=H(C(Q_t)). Cancellation
inside this complete forest gives

    F_t = 2^H_t 5^B_t / Q_t,
    U_t:=F_t(1+2^-a)=5^B_t Q0 / 2^(a-H_t) > 1.       (28)

The last inequality holds because F_t>=1 and 1+2^-a>1. The exponent
a-H_t is allowed to be negative; no illicit nonnegativity premise is
used in (28).

### 11.1 The finite normalized gap

For 0<=w<=B put N_w=5^w Q0 and

    R_w=N_w/2^floor(log_2 N_w),
    delta=min_{0<=w<=B}(R_w-1).                      (29)

Every N_w is an odd integer greater than one. Therefore
1<R_w<2 and 0<delta<1. For every integer j, positive or negative,
N_w/2^j>1 implies j<=floor(log_2 N_w), hence N_w/2^j>=R_w.
Applying this to (28) proves

    F_t >= (1+delta)/(1+2^-a).                       (30)

All normalized ratios and delta are exactly computable rational numbers.
One may use the coarser bound

    delta >= 2^-G,       G=a0+3B+1.                 (31)

Indeed floor(log_2 N_w)<=a0+3B because Q0<2^(a0+1)
and 5^w<=2^(3w); the strict inequality for w>0, and the exact floor a0
when w=0, give this integer floor bound. The positive numerator of
R_w-1 is at least one. Thus (31) is safe, with a spare factor of two.

### 11.2 A low leaf without the all-label tail or F_t<2

Suppose ALL actual leaves of C(Q_t) exceed M=2^m. Partition the forest
into upward paths by choosing one child at each internal vertex. Each
path starts at one actual leaf. Upward labels satisfy
p_next-1>=2(p-1), so a path beginning above M has reciprocal sum at
most 2/M. There are at most B mixed leaves, because each consumes at
least one unit of ordinary five charge. A pure leaf is 2^h-1 with
h>m. Distinct pure leaves have distinct h, and its path contributes
at most 4/2^h. Summing even over nonprime exponents gives

    sum_{p in C(Q_t)} 1/p <= (2B+4)/M.               (32)

This step uses complete forests and their intrinsic leaves; it does
not confuse source roots with leaves.

Choose integers A,m such that

    2^A delta >= 4,          2^m delta >= 8(B+2).     (33)

If a>=A and all leaves exceed 2^m, then (30) gives

    F_t >= (1+delta)/(1+delta/4),

whereas (32) and the elementary product bound give

    F_t <= 1/(1-delta/4).

These bounds contradict each other: after multiplying positive
denominators their difference in the required direction is
delta*(2-delta)/4>0. Thus at least one actual leaf lies below 2^m.
This is a purely rational proof; the equivalent logarithmic estimate
log F_t>delta/4 is not needed computationally.

An explicit choice using (31) is

    A=G+2,
    m=G+bitlength(B+2)+3.                            (34)

Because 2^bitlength(B+2)>B+2, (34) satisfies (33). Moreover
m<=a0+4B+6. The finite leaf alphabet is

    L(a0,B)={ordinary primes q<=2^m:
                q+1=2^h5^w, h>=1, 0<=w<=B}.

Do not remove C0 from this final local alphabet unless a separate
full-source admissibility hypothesis has established that disjointness.
Equations (20)--(21) and pi(m)<=m-1 give

    |L(a0,B)| <= pi(m)+floor((m-2)^2/4)
               <= floor(m^2/4)
               <= floor((a0+4B+6)^2/4).             (35)

Here m>=2 automatically. The simpler pi(m)+B*m bound may be used
instead. Exact enumeration may give a much smaller alphabet.

### 11.3 Coprime quotient collisions without base admissibility

Let t_i>1 be pairwise coprime odd integers, and suppose each Q_{t_i}
satisfies the local hypotheses and a0*t_i>=A. Their quotient integers
are pairwise coprime even if their full binary sources are inadmissible.
To prove this, first use

    gcd(2^(a0*t_i)+1,2^(a0*t_j)+1)=Q0.

If a prime q divided both quotients, it would therefore divide Q0.
All primes here are odd, and LTE gives

    v_q(Q_{t_i})=v_q(t_i),

so q would divide both t_i and t_j, contradiction. Consequently

    Q_{t_i} Q_{t_j} | 2^(a0*t_i*t_j)+1.             (36)

If two quotient forests share a leaf in (35), the general factor lemma
makes their product ordinary-inadmissible. Since that product divides
the joint binary source in (36), the joint source is also
ordinary-inadmissible. Any existing oversupply persists in a multiple:
its source valuations and forced row set can only increase.

Choose one alphabet leaf per quotient. This gives a finite coloring of
the qualifying pairwise coprime extensions such that each color class
consists of pairwise incompatible joint sources. Thus the independence
number of the joint-source incompatibility graph is at most
|L(a0,B)|, and (27) applies with that integer bound. This does NOT bound
the number of individually admissible quotients.

If one includes the finitely many small exponents a0*t<A, their number
for distinct odd t>1 is at most

    max(0, floor((floor((A-1)/a0)-1)/2)).             (37)

Adding (37) to (35) bounds a compatible subfamily without the lower
exponent cutoff. This still does not bound the entire extension family.

The concrete distinction between leaf intersection and direct supply
can already be seen at a0=1: Q_5=11 and Q_7=43 are individually
ordinary-admissible. Their forests share the leaf 3, but in the product
11*43 it is 11 that has two suppliers (the source and the row 43+1).
The row 11+1 is counted only once, so 3 itself is not oversupplied.
The full sources at exponents 5 and 7 are inadmissible; this is a valid
local quotient control, not an E solution.

### 11.4 Verification status of the final form

The standalone run checks 53 completely factored quotient integers,
10 individually admissible quotients, 20 nonempty low-leaf hits with
normalized rational thresholds, and 8 coprime quotient collision
certificates. Five admissible quotients sit in inadmissible full binary
sources, so the weaker local premise is exercised nonvacuously.
The common-leaf/non-direct-oversupply example above is checked exactly.
There are 2,990 signed dyadic normalization controls, including negative
denominator exponents as independent algebraic tests. No quotient with
F_t>=2 occurred in this finite range; a separate complete admissible
ordinary forest with F>2 checks that the inherited path-tail logic does
not need a global abundance bound. This separate forest is not asserted
to be a binary quotient.

The additional checks cover 68 ancestor cuts, 6 exact root-layer laws,
17 progression-root examples, 252 integer paths, 5 rational low-mass
packing models, and 12 graph edge bounds. The three exact E controls
are the known cases (a,e)=(2,1),(6,1),(18,4), all outside H2. The optional
Brun--Titchmarsh expression has only numerical sanity tests in the code;
its validity is an explicitly cited classical theorem, not a conclusion
of those computations.

Independent verdict: **PASS for the proved local quotient theorem and
its stated applications.** General H2, fixed-X binary escape, and
finiteness of all unitary perfect numbers remain OPEN. The finite
alphabet is a certificate of pairwise incompatibility, not a new
assumption that every individually admissible quotient must coexist
with every other one.
