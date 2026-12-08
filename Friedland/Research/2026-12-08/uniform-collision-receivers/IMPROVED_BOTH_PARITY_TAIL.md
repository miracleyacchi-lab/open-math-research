# Both-parity eleven-fourteenths tails at the exact critical point count

2026-12-08 JST. This is a paper theorem using the full geometric inputs
listed below. It preserves the original factor quantifiers and all three
tangent arms. It is not a Lean verification of the geometric theorem or a
complete proof of the assigned Friedland square parent.

## 1. Full inputs and exact definitions

Let `a>=257` be odd. For `nu=1,3`, put

\[
h_\nu=(a+\nu-2)/2,\qquad C=a(a-2)^2,\qquad
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

For a positive integer `g=-nu*a mod 4`, define

\[
Z_\nu(g)=ah_\nu^2-\frac{\nu a+g}{4}(a+2h_\nu-2),
\qquad
M_\nu(g)=h_\nu+2\left\lceil Z_\nu(g)/g\right\rceil.
\tag{1}
\]

The two full actual detector theorems are:

* `nu1/FULL_NU1_FIVE_SEVENTHS_CAP.md`: every positive admissible `g`
  with `7g<=5a` is universally detected on the entire actual nu1 core.
  Its largest admissible endpoint is
  \[
  G_1^{\rm new}=4\lfloor3a/7\rfloor-a.
  \tag{2}
  \]
* The frozen `../beyond-common-reserve/FULL_UNIVERSAL_DETECTOR.md`:
  the entire actual nu3 core is universally detected when
  `45g<=29a-464` and `11g<=7a-epsilon`, where
  `epsilon=4(k mod 2)` and `k=(3a+g)/4`. Its largest admissible endpoint is
  \[
  K_3=\min\left\{\left\lfloor\frac{41a-116}{45}\right\rfloor,
                       \left\lfloor\frac{10a}{11}\right\rfloor\right\},
  \qquad G_3=4K_3-3a.
  \tag{3}
  \]

Both inputs include an injective homogeneous strip map, every core-plane
type, the proper relative-Grassmannian transfer to unrestricted mixed
tuples, and the exact-budget stacking interface. The chosen head may
depend on the source plane. Individual local column lemmas would not
suffice in place of these full inputs.

To check the second floor in (3), its exact inequality is
`11k+(k mod 2)<=10a`. The slack `10a-11k` has the same parity as `k`;
it is at least one when it is nonnegative and `k` is odd. Thus this is
equivalent to `11k<=10a`. Every smaller positive admissible `g` satisfies
the same two caps.

## 2. The resulting exact sufficient tail

Define

\[
\boxed{T_{7}(a)=M_3(G_3)-1.}
\tag{4}
\]

**Theorem.** For every odd `a>=257` and every integer `m>=T_7(a)`, there
are exactly `R_a(m)` actual triples whose original tangent arms span
`C^a tensor C^m tensor C^m`. Consequently the generic rank is exactly
`R_a(m)`. A convenient uniform sufficient bound is

\[
\boxed{m\ge\left\lceil\frac{11}{14}a^2+10a+600\right\rceil.}
\tag{5}
\]

In particular the both-parity leading coefficient improves from `5/6`
to `11/14`. The threshold is sufficient, and is not claimed optimal
over all prior results. Formula (4) is the least contiguous start
obtained from these two complete cap intervals alone; earlier methods
may cover widths below it.

## 3. Exact critical remainders, including every ceiling carry

Choose `nu` according to `m=h_nu mod 2` and set

\[
q=(m-h_\nu)/2,\quad r=R_a(m),\quad k=r-aq,\quad
\gamma=4k-\nu a,\quad D=a+2m-2,\quad \sigma=rD-am^2.
\]

Direct expansion gives

\[
0\le\sigma<D,\qquad
\gamma D=C+4\sigma,\qquad
q\gamma-Z_\nu(\gamma)=\sigma.
\tag{6}
\]

Thus `gamma` is the smallest integer in its residue class at least `C/D`.
For a fixed positive admissible endpoint `g`, `gamma<=g` is equivalent
to `gD>=C`. In turn this is exactly

\[
m\ge M_\nu(g)
\quad\text{within the parity }m=h_\nu\pmod2.
\tag{7}
\]

Indeed `M_nu(g)` is the least integer of that parity at least

\[
\Theta(g)=\frac{C}{2g}-\frac{a-2}{2},
\qquad \Theta(g)\le M_\nu(g)<\Theta(g)+2.
\tag{8}
\]

For `gamma<=G_nu`, the corresponding full detector input applies.
The expected core has dimension `Z_nu(gamma)` and successive actual
heads remove it because `q*gamma>=Z_nu(gamma)` by (6). The point count
is exactly `aq+k=r`. The existing openness and cross-head conditions
are precisely those in the full inputs. Here `k<=floor(3a/7)<h_1`
for nu1 and `k<=K_3<a` for nu3, so their expected-core interfaces and
positive core-size bounds apply. No extra point is inserted to absorb
a ceiling remainder.

## 4. Why the nu3 endpoint now controls both parities

The floor estimates give

\[
G_1^{\rm new}\ge\frac{5a-24}{7},\qquad G_3\le\frac{7a}{11}.
\]

For `a>=257`, their difference is at least `(6a-264)/77>2`. Since the
two endpoints have residues differing by two modulo four, the integer
`G_3+2` has the required nu1 residue and satisfies `G_3+2<=G_1_new`.
Moreover

\[
\Theta(G_3)-\Theta(G_3+2)
  =\frac{C}{G_3(G_3+2)}
  \ge\frac{(a-2)^2}{a+2}>2,
\tag{9}
\]

where `0<G_3<a` and `a>6`. Combining (8), (9), and the monotonicity
of `M_1` in its positive argument gives

\[
M_1(G_1^{\rm new})\le M_1(G_3+2)<M_3(G_3).
\tag{10}
\]

The thresholds in (10) have opposite parities. Therefore every
integer `m>=M_3(G_3)-1` is at least its own parity threshold: the
nu3 parity starts at `M_3(G_3)`, while the preceding integer belongs
to the nu1 parity and is already covered. Conversely
`M_3(G_3)-2` fails the nu3 endpoint inequality in (7). This proves
the precise cap-interval statement in (4). The subtraction of one
is only the interleaving of the two parity classes.

## 5. A uniform polynomial bound without enumeration

For integers with denominator 45 or 11, the floor losses are at most
44/45 or 10/11. Hence

\[
G_3\ge\min\left\{\frac{29a-640}{45},\frac{7a-40}{11}\right\}>0.
\tag{11}
\]

Using (8), `M_3(G_3)` is strictly below the maximum of

\[
F_1(a)=\frac{45a(a-2)^2}{2(29a-640)}-\frac{a-2}{2}+2,
\qquad
F_2(a)=\frac{11a(a-2)^2}{2(7a-40)}-\frac{a-2}{2}+2.
\]

Put `Q(a)=11a^2/14+10a+600`. The exact differences are

\[
Q-F_1=\frac{4a^3-1517a^2+147042a-5349120}{14(29a-640)},
\qquad
Q-F_2=\frac{897a^2+52318a-334320}{14(7a-40)}.
\tag{12}
\]

For `b=a-257>=0`, the two numerators in (12) are respectively

\[
4b^3+1567b^2+159892b+142713,
\qquad 897b^2+513376b+72357359.
\]

All coefficients are positive and both denominators are positive.
Thus `M_3(G_3)<Q(a)` for every odd integer `a>=257`,
and (5) follows for the integer problem. This is an all-dimensional
inequality proof, not a search through sampled first dimensions.

For odd `a>=1277`, the second floor in (3) is the smaller one, since
`(41a-116)/45>=10a/11` is exactly `a>=1276`. In that range one may
also use the sharper sufficient bound

\[
m\ge\left\lceil\frac{11}{14}a^2+\frac{83}{98}a+13\right\rceil.
\tag{13}
\]

Indeed exact division gives

\[
F_2=\frac{11}{14}a^2+\frac{83}{98}a+
       \frac{4747}{343}+\frac{148720}{343(7a-40)}.
\]

The last two terms are at most 14 when `a>=392`. Since the tail in
(4) is `M_3-1`, (13) follows. In particular its leading coefficient
is `11/14`, as also follows directly from (3).

## 6. Exact comparison with the previously published starts

The old column is the published `T_+(a)` in
`../beyond-common-reserve/FULL_THREE_FIFTHS_TAIL.md`; it includes its
sharper nu3 endpoint but the former nu1 cap. All entries are integer
arithmetic using (1)--(4).

| a | New G1 | G3 | Previous published start | New T7 |
|---:|---:|---:|---:|---:|
|257|183|153|55,210|54,484|
|259|185|155|55,777|55,055|
|265|187|157|58,245|58,244|
|275|193|163|62,734|62,733|
|301|215|181|75,018|74,186|
|501|355|309|208,362|201,610|
|1,001|715|633|833,390|788,600|
|2,001|1,427|1,273|3,333,446|3,139,612|
|10,001|7,143|6,361|83,333,890|78,591,132|

At a=265 and a=275 the former nu3 threshold already controlled the
published start; the one-unit improvement there is solely parity
interleaving. No lost earlier band or isolated case is implied:
retain the union of this theorem and every previously proved result.

## 7. Fixed original factors before the universal target tensor

Let `N=a*m^2`. A nonzero maximal minor of the **original** tangent
matrix has size N and degree at most `2N` in each factor coordinate.
A nonzero polynomial of coordinate degree at most `2N` cannot vanish
on the whole product grid `{0,...,2N}`; prove this by induction on
the number of variables using the univariate root bound. Thus the
actual arrays `x,y,z` may be chosen in `Fin(2N+1)`, with exactly
`R_a(m)` rows, before the target tensor is specified.

For every complex target `T`, there then exist `U,V,W` such that

\[
T_{ijk}=\sum_p\left(U_{pi}y_{pj}z_{pk}
                    +x_{pi}V_{pj}z_{pk}
                    +x_{pi}y_{pj}W_{pk}\right).
\tag{14}
\]

This is the unchanged three-arm spanning interface. Dominance of the
rank-one sum parameterization gives the generic-rank upper bound;
the usual parameter dimension bound gives equality with `R_a(m)`.
Equation (14) does not assert that every tensor has CP rank `R_a(m)`.
The unbounded range of smaller widths of the assigned parent remains
open after this and the retained prior coverage.

## 8. Verification boundary

`verify_improved_tail.py` checks the displayed polynomial identities,
endpoint residues, parity interleaving, exact critical remainders,
and tables using exact arithmetic. These checks protect transcription.
They do not replace the general geometric inputs or their independent
paper reviews. No new geometric Lean theorem is claimed.
