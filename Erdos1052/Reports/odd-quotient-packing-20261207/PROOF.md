# Odd source quotients: effective leaf witnesses and incompatibility packing

2026-12-07 JST. M: paper proof, with a separately identified Matveev-dependent
refinement. C: executed finite regressions. Original H2 and Erdős #1052 remain
OPEN. No new Lean execution or kernel acceptance is claimed.

## 0. Continuity, target, and the actual increment

Starting main is 178147928dcc4eb0ab9999d9b9336a894a540a14; starting ledger blob
74c6f0c4e4d4bfa746f25fcef141ff6bc6bd1a9d was read before this continuation.
The exact target is
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.
The saved source blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and declaration
blob b9ea54b770ec502f2dc5884bfa3e4178546b9985 are unchanged; TARGET_H2.txt
contains the declaration. In particular H2 includes even e, assumes e>=41,
and only requires e=1 mod6 WHEN e is odd. It does not assume that e is odd.

The prior odd-source-obstructions report proved exact factor compatibility,
small-support obstruction certificates, the old-vertex order boundary, and
moving-root necessity. It did not give upper bounds for the labels of newly appearing roots
or their paths. The present work supplies an effective finite leaf set for
every sufficiently large admissible odd quotient at a specified LOCAL
five-charge bound, and counts families whose COMPLETE forests do not overlap.
It also converts repeated leaves into incompatible joint-source exponents.

This is an integration and extension to weaker local hypotheses, not a claim that the
underlying logarithmic gap, leaf counting, or shared-subtree idea was unknown.
The closest prior proof is auxiliary-prime-local-charge, Section6, which
already uses a three-base Matveev gap and low leaves for layers in an actual
host. Shared-frontier-ray-gap, Section4, already forces repeated bounded
incomparable subtrees in divergent actual-source families. Here the baseline
is fixed, normalization precedes the logarithmic theorem, and the main local
statement needs neither an exact E completion nor an abundance upper bound.
The cross-quotient packing requires no common actual host. HISTORY_AUDIT.md
and history-manifest.json identify the 20 targeted original reports reread.

## 1. Definitions: ordinary admissibility, complete forests, and local charge

An ordinary prime is a prime outside {2,5}. For a positive integer T, let C(T)
be its intrinsic ordinary closure: include every ordinary prime dividing T,
then every ordinary prime dividing p+1 for each included p, and iterate.
Every child q of p satisfies q<p, so the process terminates. Labels and rows
are sets: traversing a vertex twice does not create a second copy of its row.

For q in C(T), define

\[
s_T(q)=v_q(T)+\sum_{p\in C(T)}v_q(p+1).
\]

T is ordinary-admissible when every s_T(q)=1. This condition includes source
prime powers, prime powers in rows, and repeated suppliers. Under it the
ordinary roots are the ordinary prime factors of T, each nonroot has exactly
one ordinary parent, and the complete descendant sets of different roots
are disjoint. This is the complete forest used below.

For each vertex let h_p=v_2(p+1)>=1 and w_p=v_5(p+1)>=0. Put

\[
H(T)=\sum_{p\in C(T)}h_p,\quad
W(T)=v_5(T)+\sum_{p\in C(T)}w_p,\quad
F(T)=\prod_{p\in C(T)}\frac{p+1}{p}.
\tag{1}
\]

A leaf has no ordinary child, equivalently p+1=2^h5^w. It is an actual prime
vertex, not a formal integer label. A pure leaf has w=0, a mixed leaf w>=1.

For ODD ordinary-admissible T, cancellation of the ordinary labels gives

\[
\boxed{T F(T)=2^{H(T)}5^{W(T)}.}
\tag{2}
\]

The direct v_5(T) term is essential. The empty forest is permitted, with
F=1 and H=0. There is no assumption F<2 in the principal theorem.

Fix a0>=1, and for odd t>1 write

\[
Q_0=2^{a_0}+1,\qquad a=a_0t,\qquad
Q_t=\frac{2^a+1}{Q_0}\in\mathbb N.
\tag{3}
\]

The main local hypotheses are ONLY that Q_t is ordinary-admissible and
W(Q_t)<=B, where B>=0 is a specified integer. Ordinary admissibility of the
full source 2^a+1, of Q0, or an exact unitary-perfect completion is not needed.

## 2. An exact finite gap which does not depend on the forest's own charge

For 0<=w<=B define, using integer bit lengths,

\[
d_w=\lfloor\log_2(5^wQ_0)\rfloor,\qquad
R_w=\frac{5^wQ_0}{2^{d_w}},\qquad
\boxed{\delta(a_0,B)=\min_{0\le w\le B}(R_w-1).}
\tag{4}
\]

Every numerator is odd and greater than one. Consequently
1<R_w<2 and 0<delta<1. This is an EXACT rational minimum over B+1 integers;
it is not an assumed Diophantine separation or a search cutoff.

**Normalization lemma.** If v is any integer and 5^w Q0/2^v>1, then
v<=d_w and hence 5^w Q0/2^v>=R_w. Negative v are allowed.

Apply (2) to Q_t and set H=H(Q_t), W=W(Q_t). Then

\[
U_t:=\frac{5^WQ_0}{2^{a-H}}
       =(1+2^{-a})F(Q_t)>1.
\tag{5}
\]

The normalization lemma, applied to W<=B, gives

\[
\boxed{U_t\ge1+\delta(a_0,B).}
\tag{6}
\]

This argument never bounds a-H and does not apply a logarithmic-form theorem
with that potentially uncontrolled coefficient. It also works when H>a.

If

\[
\boxed{2^a\delta(a_0,B)\ge4,}
\tag{7}
\]

then, with epsilon=2^-a<=delta/4,

\[
F(Q_t)\ge\frac{1+\delta}{1+\delta/4},\qquad
\log F(Q_t)>\delta/4.
\tag{8}
\]

For the logarithmic assertion use log(1+delta)>delta/(1+delta)>=delta/2
and log(1+epsilon)<=epsilon. In particular the forest is nonempty under (7).
Section3 also gives a wholly rational proof, so logarithms are not essential
to the elementary version.

## 3. Low leaves are unavoidable: a local theorem without F<2

**Path lemma, inherited mechanism.** Choose one child at every internal
vertex and keep the corresponding edges. This partitions all vertices into
ascending paths, each starting at a distinct actual leaf. On a path with
successive labels p,q, q+1 is a positive even multiple of p, so

\[
q-1\ge2(p-1).
\]

Thus a path starting at a leaf ell has reciprocal sum less than 2/(ell-1).
No depth, root-count, branching, or own-charge bound is used.

Suppose all leaves exceed M=2^m, with integer m>=2. There are at most B mixed
leaves, since each consumes a distinct positive row contribution to W<=B.
Their paths contribute at most 2B/M. Pure leaves have the distinct form
2^h-1 with h>=m+1. Summing over ALL such integer h, including composite ones,
is an upper bound, and

\[
\sum_{h\ge m+1}\frac{2}{2^h-2}
\le4\sum_{h\ge m+1}2^{-h}=\frac4M.
\]

It follows that

\[
\boxed{\sum_{p\in C(Q_t)}\frac1p\le\frac{2B+4}{2^m}.}
\tag{9}
\]

**Theorem 1 (effective leaf witness).** Assume the local hypotheses of
Section1. Choose a and m satisfying

\[
\boxed{2^a\delta\ge4,\qquad 2^m\delta\ge8(B+2).}
\tag{10}
\]

Then C(Q_t) has an actual leaf ell<=2^m.

Proof. If it had none, (9) would give log F<=sum 1/p<=delta/4,
contrary to (8). For an entirely rational alternative, the sum s of these
reciprocals is at most delta/4<1. For nonnegative x_i with sum s<1,
prod(1+x_i)<=1/(1-s), by expansion or by prod(1-x_i)>=1-s. Hence
F<=1/(1-delta/4). But

\[
\frac{1+\delta}{1+\delta/4}>
\frac1{1-\delta/4}
\]

because the difference after positive cross multiplication is
delta(2-delta)/4>0. This contradicts (8). QED.

Both thresholds in (10) can be computed using integer comparisons. Define
A as the least nonnegative integer with 2^A delta>=4, and m as the least
integer with 2^m delta>=8(B+2). Then every admissible quotient with a>=A
has the claimed leaf. These are sufficient thresholds, not exponent upper
bounds or assertions that all admissible quotients below them are known.

## 4. The finite leaf alphabet and a packing theorem

Define the finite set

\[
\mathcal L(a_0,B;m)=
\{\ell\le2^m:\ell\text{ ordinary prime},\
  \ell+1=2^h5^w,\ h\ge1,\ 0\le w\le B\}.
\tag{11}
\]

The dependence on a0 is through the chosen threshold m. For pure leaves,
h is prime and h<=m, so there are at most pi(m) possibilities. For a mixed
leaf, odd ell<=2^m implies ell+1<=2^m. Since 5^w>2^(2w), its pair obeys
h+2w<=m-1. The number of integer pairs h,w>=1 satisfying this last inequality
is floor((m-2)^2/4). Therefore

\[
\boxed{|\mathcal L|\le
\pi(m)+\left\lfloor\frac{(m-2)^2}{4}\right\rfloor
\le\left\lfloor\frac{m^2}{4}\right\rfloor.}
\tag{12}
\]

The final inequality uses pi(m)<=m-1, valid for m>=2. This counts an
upper set of possible pairs; composite labels or labels forbidden by a
background can be removed. One may instead enumerate the exact small set
by integer primality tests when its heights are practical.

**Theorem 2 (packing complete quotient forests).** Fix a0,B and a common
threshold m as in (10). Any family of quotients Q_t satisfying the local
hypotheses, a0t>=A, and whose complete ordinary vertex sets C(Q_t) are
pairwise disjoint has at most |L| members, hence at most floor(m^2/4).

Proof. Select one leaf in L from each forest by Theorem1. Disjoint forests
select different labels. QED.

The statement does not require the multipliers t to be prime, or pairwise
coprime, or the quotients to lie in one actual host. The entire forest
disjointness is essential. Disjoint root sets alone do not suffice.

### Explicit elementary bounds valid for every B

Since 1<=d_w<=a0+3B, the positive rational R_w-1 has denominator dividing
2^(a0+3B). It is safe to put

\[
G_0=a_0+3B+1,\quad A_0=G_0+2,\quad
m_0=G_0+\operatorname{bl}(B+2)+3,
\tag{13}
\]

where bl(n)=floor(log2 n)+1 for positive integers. Then delta>=2^-G0,
2^A0 delta>=4, and 2^m0 delta>8(B+2). Thus

\[
\boxed{|\mathcal F|\le\left\lfloor m_0^2/4\right\rfloor
\le\left\lfloor(a_0+4B+6)^2/4\right\rfloor}
\tag{14}
\]

for pairwise disjoint forests with a>=a0+3B+3. The last inequality uses
bl(B+2)<=B+2. No external analytic theorem is used in (13)-(14).

For a family indexed by DISTINCT t, cases with a<A0 contribute only finitely
many further indices (at most A0-1 suffices). One must not multiply this
count by an unspecified number of e values or count repeated presentations.

## 5. Matveev refinement: O(log squared B) packing at a fixed baseline

This section uses a cited external theorem, not a numerical conjecture.
The positive-rational multiplicative form of Matveev is stated explicitly
in Languasco, Luca, Moree and Togbé (2025), Theorem2.1 [E1]: for nonzero
integer exponents, positive rational bases, Lambda=prod gamma_i^b_i-1!=0,
and D>=max|b_i|,

\[
\log|\Lambda|>
-1.4\,30^{k+3}k^{4.5}(1+\log D)\prod_i h(\gamma_i).
\tag{15}
\]

For an integer gamma>1, h(gamma)=log gamma. The cited paper attributes this
form to Bugeaud--Mignotte--Siksek based on Matveev. The external theorem is
not reproved here. Its publisher text and precise hypotheses were read.

Apply (15) ONLY to R_w-1 from (4), with bases 5,2,Q0 and exponents w,-d_w,1.
For w=0 omit the zero exponent and base5. Multiplicative independence of
the bases is not required; Q0 may itself be a power of5. The expression is
nonzero because its numerator is odd. All coefficients have magnitude at
most D=a0+3B+1. Define

\[
\boxed{G=10^{12}(a_0+2)
  \bigl(\operatorname{bl}(a_0+3B+1)+2\bigr)},\qquad
\boxed{m_1=G+\operatorname{bl}(B+2)+3.}
\tag{16}
\]

Here is an intentionally loose, explicit constant check. Replacing1.4 by2,
3^4.5 by3^5, log2 by1, log5 by2, and log Q0 by a0+1 bounds the coefficient
in the three-base case by
708588000000(a0+1)<10^12(a0+2). The two-base coefficient is smaller.
For b=bl(D), (1+log D)/log2<b+2. Therefore

\[
\boxed{\delta(a_0,B)>2^{-G}.}
\tag{17}
\]

For a>=G+2, the pair of thresholds (10) follows with m=m1. Consequently

\[
\boxed{|\mathcal F|\le\left\lfloor m_1^2/4\right\rfloor
       =O_{a_0}(\log^2(B+2))}
\tag{18}
\]

for the same pairwise disjoint COMPLETE quotient forests. The constants are
effective and deliberately large. For fixed a0, G and m1 are O(log(B+2));
no claim is made that this numerical bound improves the exact finite-gap
calculation at modest B. In fact the exact calculation in Section8 is much
sharper for the displayed parameters. Adding at most G+1 small-exponent
DISTINCT indices still gives O_a0(log^2(B+2)) for a pairwise disjoint family
over all odd t>1. This is a family-size bound under disjointness, not a bound
on a or t for an individual quotient.

## 6. Coprime extensions: shared leaves certify incompatible joint sources

Let t,u>1 be odd and coprime. Then

\[
\boxed{\gcd(Q_t,Q_u)=1.}
\tag{19}
\]

Proof. The familiar plus-source gcd identity gives
gcd(2^(a0t)+1,2^(a0u)+1)=Q0. Thus any common prime of the quotients must
divide Q0. For such an odd prime p, LTE gives
v_p(Q_t)=v_p(t) and v_p(Q_u)=v_p(u). A common prime would divide both t and
u, a contradiction. There is no prime2, since all numbers are odd. QED.

Both quotients divide 2^(a0tu)+1, so their coprimality implies that their
PRODUCT divides it. Inherit the exact factor lemma from the previous
odd-source-obstructions report: for ordinary-admissible odd factors,
the product is ordinary-admissible if and only if their complete ordinary
closures are disjoint. For completeness, if the closures intersect, take
their largest common vertex r. Its two suppliers cannot be the same ordinary
parent, since that parent would be a larger common vertex. If either supply
is from a source, the source occurrences remain distinct. Thus r is supplied
at least twice in the product closure. Conversely disjoint complete forests
have no cross-supply. This also proves failure is inherited by any multiple.

It follows that

\[
\boxed{C(Q_t)\cap C(Q_u)\ne\varnothing
\Longrightarrow 2^{a_0tu}+1\text{ is ordinary-inadmissible}.}
\tag{20}
\]

A common leaf in the finite alphabet is a sufficient witness of the
intersection. The vertex actually oversupplied need not be that leaf or
lie below the same cutoff. Its two source-to-vertex paths can be large.

**Exact control.** For a0=1,t=5,u=7 the quotients are11 and43. Their forests
are 11->3 and43->11->3. The common leaf is3, but the oversupply occurs at11:
one supply is the quotient11 and another is the row43+1=4*11. The row11+1
is counted ONCE in the union, so it does not give a second supply to3. This
guards against incorrectly treating shared leaves as direct duplicate rows.
These two full original sources are already inadmissible; the example is
an exact local quotient control, not an E or H2 solution.

For a0=2,t=3,u=5, Q_t=13 and Q_u=205. Both quotients and both original binary
sources are ordinary-admissible. The forests share the leaf7 through
13+1=2*7 and41+1=2*3*7, so the joint source at a=30 is inadmissible. This
collision is prior work, retained as a genuine full-source control.

### A finite cover by incompatible classes and a density consequence

Take any finite family of pairwise coprime odd multipliers satisfying the
local hypotheses and the large-exponent threshold. Give each member the
label of one of its leaves in L. Equal labels give intersecting forests and
therefore incompatible joint sources by (20). Thus the family is covered
by at most N=|L| classes, each pair within a class being incompatible.

If the family has r members and E_bad denotes the number of unordered pairs
whose joint source is ordinary-inadmissible, then, for N>=1,

\[
\boxed{E_{\rm bad}\ge
\max\left(0,\left\lceil\frac{r(r-N)}{2N}\right\rceil\right).}
\tag{21}
\]

Indeed class sizes r_i give E_bad>=sum binom(r_i,2), and Cauchy gives
sum r_i^2>=r^2/N. A larger certified upper bound for N, including floor(m^2/4),
may replace it with a weaker valid bound. In particular, if ALL pairwise
joint sources are ordinary-admissible, the family has at most N members.
The converse implication from disjoint old quotients to admissibility of
the entire joint source is NOT asserted: the joint source also has new
factors absent from the two quotients.

An infinite family can have infinitely many members sharing the same leaf,
and hence infinitely many incompatible PAIRS. Nothing in (18) or (21)
excludes its individual members. This is the remaining logical distinction.

## 7. Relation to exact E and to the previous moving-root obstruction

In the repeated-prime5 branch write

\[
N=2^a5^e\prod_{p\in P}p,\quad
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p.
\tag{22}
\]

Here P is a set of distinct ordinary primes. Every ordinary valuation on
the right is one, so all its forced source forests are ordinary-admissible,
with disjoint supply. For any divisor a0 of a with odd quotient a/a0,
factor 2^a+1=Q0 Q_t. The factor lemma gives disjoint complete forests
C(Q0),C(Q_t), and the relative charge identity is exactly

\[
\boxed{W(Q_t)=X(a)-X(a_0),}\qquad
X(s)=v_5(2^s+1)+\sum_{p\in C(2^s+1)}v_5(p+1).
\tag{23}
\]

No common value of e or X across different solutions is required. A total
bound X(a)<=K implies the local bound B=K-X(a0), provided it is nonnegative.
The theorem is parameterized by every B; it does not posit a universal
bound on X. Known forced labels from C(Q0) or from a fixed five-source
background may be deleted from the leaf alphabet. If this exhausts the
alphabet, the corresponding large extension is excluded. Exhaustion is
not established for the general H2 branch.

For prime t=ell>5, ell not dividing a0, and ell larger than all ordinary
factors of Q0, the previous order theorem shows every new ordinary root
p satisfies p>=2b ell+1, where b=2^v2(a0). One way to see this is that the
half-order ord_p(2)/2 divides a0 ell but not a0, and has dyadic part b. Its
odd part contains ell. Thus, once 2b ell+1>2^m, the low leaf forced here is
strictly INTERNAL in the new forest. The ancestor root is large while a
descendant comes from a fixed finite set. This complements the previous
finite-divisibility-sieve escape; it does not contradict it. The shared leaf
depends on the closure and need not give a fixed forbidden divisor of ell.

The largest surviving isolated path from the previous report,
199->6520831->13041661 at a=2173610, remains a PARTIAL path. No full
factorization or complete closure of that enormous binary source has been
obtained here, and the current theorem does not exclude it. The present
alphabet can include199. No new large-source scan was run.

## 8. Exact finite illustrations of the general formula

The following rows use the exact minimum (4), the least thresholds in (10),
and enumeration ONLY of the resulting finite smooth-leaf alphabet. They do
not assume that actual solutions have one of the displayed B values.

| Baseline a0 | Local charge bound B | Sufficient a>=A | m | M=2^m | Exact leaf alphabet size |
|---:|---:|---:|---:|---:|---:|
|2|0|4|6|64|3|
|2|3|5|8|256|7|
|2|20|6|12|4096|11|
|2|40|9|16|65536|19|
|10|0|12|14|16384|5|
|10|3|12|16|65536|15|
|10|20|12|18|262144|23|
|10|40|12|19|524288|24|

For example, with a0=2 and B<=20, every ordinary-admissible quotient with
a>=6 must use one of the eleven leaves
3,7,19,31,79,127,199,499,1249,1279,1999, all below4096. Consequently twelve
such quotients cannot have pairwise disjoint complete forests. For a family
of pairwise coprime multipliers, some pair has an inadmissible joint source.
This does not say there are only eleven quotients. The threshold on a is a
LOWER threshold for the leaf conclusion.

## 9. Root-layer resource transport: a precise corollary of earlier results

This section requires exact E (22). It is a useful quantitative integration
of earlier theorems, not the new local packing argument.

Let R be the set of true ordinary roots of the binary source, r=|R|,
c=v5(2^a+1), H_R=sum_R h_p, W_R=sum_R w_p, and let J be the product of ALL
immediate ordinary children of those roots. Unique supply makes these
children distinct. Multiplying the root rows gives the exact identity

\[
\boxed{J=\frac{(2^a+1)F(R)}{2^{H_R}5^{c+W_R}}.}
\tag{24}
\]

The same root-removal balance already appears in two-source-cap. Source
roots have h_p<=2; when a is even, they have h_p=1. For the latter,
ord_p(2) has 2-adic valuation at least2, so p=1 mod4. For the former, p=7
mod8 would make2 a square in a group of order twice an odd number, and
therefore give odd order, incompatible with2^a=-1 modp.

The leaf-budget-root-mass theorem gives, for a>=64 and X<=K,

\[
r\le E(a,K):=19\sqrt{a/\log_2 a}+K.
\tag{25}
\]

Its hypotheses apply to complete root trees with V=sum h<=a and W=sum w<=K.
The underlying bound is r<=pi(T)+V/T+min(V,W,(9VW/2)^(1/3)); choose
T=sqrt(a log2a) and use min(...)<=K. We have reread this original proof.

Using c+W_R<=X<=K in (24), for even a we obtain

\[
\boxed{\log_2 J>a-19\sqrt{a/\log_2a}-K(1+\log_25).}
\tag{26}
\]

For odd a replace19 by38 and the coefficient1 of K by2. Since
H(D2)=a-Y, Y=floor(log2 5^X), the total own-2 charge below the root layer is
exactly a-Y-H_R, and is at least a-E(a,K)-K log2 5 for even a. Thus fixed K
and a tending to infinity force J>=2^(a-o(a)) and an a-o(a) share of the
own-2 charge below the roots.

These are LOWER bounds on necessary descendant resources. They are not
upper bounds on J, forest depth, or a. Internal vertices do not inherit
h_p=1, so one cannot repeat the root step at every depth. The existing
uniform label tail already controls the small contribution of large roots;
reproving root negligibility alone would not address these descendants.

## 10. Verification, precedence, and the unresolved obligation

audit.py is a new primary implementation. independent_check.py is a separate
implementation by a second agent and imports neither the primary code nor
its output. Both were executed. Residue checks and an independent Matveev
proof review are also saved. Exact counts, versions, hashes, source manifest,
and replay status are in verification.json. Tests use complete finite
factorizations for their admitted small fixtures, plus separately labelled
arithmetic or relaxed-forest controls. A relaxed forest with F>2 checks the
tail's lack of an F<2 requirement; no quotient with F>2 was found in these
small tests. There are no new actual H2 solutions or large-prime H2 pairs.

The elementary proof is universal and does not depend on a numerical search
limit. The polylogarithmic form additionally depends on the cited Matveev
theorem. Finite execution checks the integer normalization, cancellation,
thresholds, leaf enumeration, and collision logic; it does not verify the
external analytic theorem, or prove global finiteness by computation.

The targeted history audit read20 original internal reports at the immutable
start commit and verified their Git blobs. The broader literature audit from
the preceding reports is retained, including Graham1989, DeBoer1993 and the
Hargrave v2 paper / v6 supporting bundle. Those papers are not all reread or
rebuilt in this turn. The full archive has not been reproved. No worldwide
priority assertion is made for the elementary mechanisms assembled here.

The remaining possibility is an unbounded family of individually admissible
quotients repeatedly using one or more of the same low leaves, whose growing
ancestor paths make their pairwise joint sources inadmissible. Such an
incompatible family is allowed by the theorem. To prove H2, one still needs
to exclude individual large extensions using their ACTUAL two-source
equations, or establish a further property that prevents this repeated-leaf
regime. No such bridge is assumed in this report. The constants in the
polylogarithmic bound depend on the fixed a0; the result does not supply a
uniform bound when the baseline itself varies or its dyadic part increases.
Unbounded global X remains uncontrolled as well.

## References

[E1] A. Languasco, F. Luca, P. Moree, A. Togbé, Sequences of integers generated
by two fixed primes, Abhandlungen aus dem Mathematischen Seminar der
Universität Hamburg95 (2025),123-148, Theorem2.1.
https://doi.org/10.1007/s12188-025-00293-9 . Publisher theorem text read this turn.

[E2] E. M. Matveev, An explicit lower bound for a homogeneous rational linear
form in the logarithms of algebraic numbers, II, Izvestiya Mathematics64
(2000),1217-1269, https://doi.org/10.1070/IM2000v064n06ABEH000314 .
The explicit rational formulation used here was checked in [E1].

[I1] Odd source obstructions (2026-12-06), PROOF.md, report commit
4305d0be105a62f86bfe75927a2c5b76ca719b21, blob
05652bd6255b9e64e40c5ba6edcf2eaa71577cbd: factor lemma, relative charge,
source order, finite-sieve boundary.

[I2] Auxiliary prime local charge (2026-12-05), PROOF.md, blob
b51ac23e6467218860d30ed24e61c018350188e3, Section6: closest local-gap / leaf
packing precedent; Section5: existing divisor-count exponent2+epsilon.

[I3] Shared frontier ray gap (2026-12-05), PROOF.md, blob
79cbb39d346803f074777d37a10275bf7c46b122, Sections2,4: uniform tails and
repeated bounded actual subtrees across solutions.

[I4] Low transfer cone (2026-12-05), PROOF.md, blob
d6545b778e31142ecd292bb36a2eeafc1de96ceb: prior actual-common-host finiteness.

[I5] Leaf budget root mass (2026-12-04), PROOF.md, blob
11de0a333522d65c72df29d9aca88810720502ed: leaf counting and root count.

[I6] Two source cap (2026-12-03), README.md, blob
84408d4a39fe9df8745a3e71776c4611709fe123: pre-existing root-removal identity.

[I7] Source path dyadic valuation (2026-12-06), PROOF.md, blob
5f0052ff451f32a9e32817d57bd1fe6ed2579aac: source-root heights and path bounds.

All internal paths and immutable URLs are expanded in history-manifest.json
and HISTORY_AUDIT.md. The current public original statement was also checked:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean .
It continues to label the original finiteness theorem research open.
