# Both-parity five-sixths tails from full actual paired detectors

2026-12-08 JST. The full geometric input is proved in
`FULL_UNIVERSAL_DETECTOR.md` and independently reviewed at its final
hash in `FULL_UNIVERSAL_INDEPENDENT_AUDIT.md`. This note gives its
critical-count consequences. The cap-20 intermediate theorem in
`EXACT_SHARP_TAIL.md` is retained. No geometric Lean verification or
complete solution of the assigned Friedland parent is asserted.

## 1. The one required full geometric input

Let a=2s+1>=257 be odd. The full detector theorem proves the following
complete statement:

> For every positive gamma with gamma=a (mod 4) and 5gamma<=3a, the
> full actual nu3 width-two family universally detects every
> gamma-plane in the entire core conormal on a suitable common mixed
> tuple, with exactly k=(3a+gamma)/4 mixed points, an injective
> 3a-column homogeneous map, and the inherited unrestricted-core
> openness and exact-budget stacking interface.

The head is permitted to depend on the plane. The cited full proof
covers all core plane types at a suitable common mixed tuple and
establishes the unrestricted interface. Its sharper intersection of
two caps is also available and is used in Section 7 below.

Retain the already proved nu1 cap.
Use the exact definitions

\[
C=a(a-2)^2,\quad h_\nu=\frac{a+\nu-2}{2},\quad
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\]

\[
Z_\nu(g)=ah_\nu^2-\frac{\nu a+g}{4}(a+2h_\nu-2),\qquad
M_\nu(g)=h_\nu+2\left\lceil Z_\nu(g)/g\right\rceil.
\]

For positive g of residue -nu a modulo four, M_nu(g) is the least
integer of parity h_nu at least `Theta(g)=C/(2g)-(a-2)/2`.

## 2. Exact three-fifths tail and explicit bound

Define the largest admissible caps

\[
G_1=4\lfloor2a/5\rfloor-a,\qquad
K_{3,3/5}=\lfloor9a/10\rfloor,\qquad
G_{3,3/5}=4K_{3,3/5}-3a,
\]

and

\[
T_{3/5}(a)=\max\{M_1(G_1),M_3(G_{3,3/5})\}.
\]

Every integer m>=T3/5(a) admits
exactly R_a(m) fixed actual triples whose original three tangent arms
span C^a tensor C^m tensor C^m. In particular a sufficient bound is

\[
\boxed{m\ge
\left\lceil\frac56a^2+\frac76a+17\right\rceil.}                 \tag{1}
\]

Thus this **both-parity** tail has leading coefficient 5/6.
The earlier nu1 tail already had that coefficient for one parity; the
new geometric input supplies the other parity at the same order.

## 3. Exact critical count and the full-input deduction

For a width of parity h_nu, put

\[
q=(m-h_\nu)/2,\quad r=R_a(m),\quad k=r-aq,\quad
\gamma=4k-\nu a,\quad D=a+2m-2,\quad\sigma=rD-am^2.
\]

The identities already proved in `EXACT_SHARP_TAIL.md`, Section 2, are

\[
0\le\sigma<D,\quad\gamma D=C+4\sigma,\quad
q\gamma-Z_\nu(\gamma)=\sigma.
\]

They show that gamma is the smallest integer in the required residue
class at least C/D. Consequently m>=M_nu(G_nu) is exactly the
condition 0<gamma<=G_nu at that width. For nu3 the proved full
detector therefore applies to every critical ceiling carry, with no
extra points. For nu1 the retained theorem applies unchanged.

The nu3 mixed count satisfies k<=floor(9a/10)<a, so the expected-core
rank and Z3(gamma)>gamma checks in the cap-20 proof remain valid.
Successive heads remove the complete core conormal because
q gamma>=Z3(gamma), with total count aq+k=r. The unrestricted-core and
cross-head opens are exactly those in the proved full interface.

## 4. Exact floor error and the constant 17

Since a is odd, the remainder of 9a upon division by ten is at most
nine. Hence

\[
G_{3,3/5}\ge\frac{3a-18}{5}>0.
\]

Likewise the remainder of 2a modulo five is at most four, giving

\[
G_1\ge\frac{3a-16}{5}>\frac{3a-18}{5}.
\]

Using the common lower bound and the strict rounding allowance of two,
both parity-specific thresholds are less than

\[
\frac{5a(a-2)^2}{6a-36}-\frac{a-2}{2}+2.
\]

Exact division gives

\[
\frac{5a(a-2)^2}{6a-36}-\frac{a-2}{2}
=\frac56a^2+\frac76a+\frac{43}{3}+\frac{80}{a-6}.              \tag{2}
\]

For a>=257 the last term decreases, and at a=257

\[
\frac{43}{3}+\frac{80}{251}+2
=\frac{12539}{753}=17-\frac{262}{753}<17.
\]

This proves (1).

## 5. Exact examples and all inherited coverage

The exact values below compare the proved three-fifths corollary with
the cap-20 intermediate result. The sharper endpoint in Section 7 can
further reduce these sufficient starts.

| a | G1 | G3,3/5 | M1 | M3 | T3/5 | Established T20 | Explicit bound (1) |
|---:|---:|---:|---:|---:|---:|---:|---:|
|257|151|153|55,210|54,485|55,210|60,865|55,358|
|259|153|155|55,777|55,056|55,777|61,408|56,220|
|301|179|177|75,018|75,867|75,867|81,397|75,869|
|501|299|297|208,362|209,767|209,767|228,231|209,769|
|1,001|599|597|833,390|836,185|836,185|902,755|836,186|
|10,001|5,999|5,997|83,333,890|83,361,685|83,361,685|90,027,415|83,361,686|

The three-fifths nu3 cap contains the cap-20 range, so
`G3,3/5>=G3,20` and `T3/5<=T20`. Retain
the minimum with every previously proved both-parity threshold, plus
all earlier one-parity coverage, opposite-parity bands and isolated
formats. No claim of optimality over those unions is made.

## 6. Original grid quantifiers and limits

For N=am^2, a nonzero original N-square tangent minor has degree at
most 2N in each factor coordinate. Therefore, exactly as in
`EXACT_SHARP_TAIL.md`, Section 5, the fixed arrays x,y,z may be chosen
in Fin(2N+1) with exactly R_a(m) triples **before** the universal
quantifier over the complex target tensor. For every target T there
then exist U,V,W such that

\[
T_{ijk}=\sum_p(U_{pi}y_{pj}z_{pk}
              +x_{pi}V_{pj}z_{pk}+x_{pi}y_{pj}W_{pk}).
\]

This preserves the original three-arm interface and does not claim
that the maximum tensor rank equals its generic rank. The remaining
assigned-parent widths still include an unbounded smaller-width range,
even after the sharper threshold below and historical coverage are
taken into account.

## 7. Sharper intersection endpoint and the inherited nu1 threshold

The full theorem actually proves every positive admissible gamma with

    45gamma<=29a-464, 11gamma<=7a-epsilon,

where epsilon is 0 or 4 as required by the paired count. For
`k=(3a+gamma)/4`, one has epsilon=4(k mod 2). Thus the first cap is
`k<=floor((41a-116)/45)`. The second is

    11k+(k mod 2)<=10a.

This is exactly `k<=floor(10a/11)`: the nonnegative slack 10a-11k
has the same parity as k, so it is at least one when k is odd. Define

\[
K_3^+=\min\left\{
 \left\lfloor\frac{41a-116}{45}\right\rfloor,
 \left\lfloor\frac{10a}{11}\right\rfloor\right\},\qquad
G_3^+=4K_3^+-3a,
\]

\[
T_+(a)=\max\{M_1(G_1),M_3(G_3^+)\}.
\]

Every positive admissible gamma<=G3+ satisfies both caps. The complete
critical-count proof in Section 3 therefore applies with G3+ and gives
the original integer-grid tangent statement for every m>=T+(a).
The point count still satisfies k<=K3+<a. Since G3+ contains the
three-fifths cap, T+(a)<=T3/5(a).

For every odd a>=277 there is a simpler exact identity:

\[
\boxed{T_+(a)=M_1(G_1).}                                      \tag{3}
\]

To prove it, put g=G1+2. Its residue is a modulo four. Since
G1<=3a/5,

\[
45g\le27a+90\le29a-464\quad(a\ge277),
\]

and

\[
11g\le33a/5+22\le7a-\epsilon\quad(a\ge65).
\]

Thus g<=G3+. Moreover

\[
\Theta(G_1)-\Theta(G_1+2)
=\frac{a(a-2)^2}{G_1(G_1+2)}
>\frac{(a-2)^2}{a+2}>2.
\]

The first strict inequality uses G1<a; the last holds for a>6.
Rounding M3 upward by less than two therefore gives

\[
M_3(G_3^+)\le M_3(g)<\Theta(g)+2
                    <\Theta(G_1)\le M_1(G_1).
\]

This proves (3). The earlier nu1 bound consequently becomes a
**both-parity** sufficient bound for every odd a>=277:

\[
\boxed{m\ge
\left\lceil\frac56a^2+\frac{11}{18}a+13\right\rceil.}          \tag{4}
\]

In fact (4) holds for all odd a>=257. Only ten smaller odd axes remain
after (3), and their exact values are:

| a | G3+ | M1(G1) | M3(G3+) | T+(a) | Bound (4) |
|---:|---:|---:|---:|---:|---:|
|257|153|55,210|54,485|55,210|55,211|
|259|155|55,777|55,056|55,777|56,073|
|261|157|56,350|55,629|56,350|56,940|
|263|159|56,927|56,210|56,927|57,815|
|265|157|57,510|58,245|58,245|58,696|
|267|159|59,583|58,830|59,583|59,584|
|269|161|60,172|59,423|60,172|60,479|
|271|163|60,767|60,020|60,767|61,380|
|273|165|61,366|60,621|61,366|62,288|
|275|163|61,971|62,734|62,734|63,202|

Every T+ in this finite table is at most (4), completing the uniform
a>=257 claim. It would be incorrect to assert (3) for all a>=257:
a=265 and a=275 are explicit exceptions to that equality.

All older coverage is retained by taking the union with this stronger
tail and all previous bands and isolated formats. The exact thresholds
are sufficient starts, not an optimality claim over that union.

## 8. Verification and final scope

`verify_three_fifths_tail.py` records exact cap, threshold, critical
ceiling, division and endpoint checks, including the ten finite axes
in Section 7 and the strict threshold comparison for larger axes.
The all-dimensional inequality proves (3); the finite controls check
its arithmetic transcription. They do not replace the independently
audited geometric input. `FULL_TAIL_SOURCE_MANIFEST.json` pins the
full theorem, its review and the inherited arithmetic/grid sources.

The strongest conclusion of this note is the original fixed-factor
three-arm statement at exactly R_a(m) points for every odd a>=257 and
m>=T+(a), with the uniform sufficient bound (4). The range below that
threshold, after all historical coverage is retained, is not resolved
by this tail theorem.
