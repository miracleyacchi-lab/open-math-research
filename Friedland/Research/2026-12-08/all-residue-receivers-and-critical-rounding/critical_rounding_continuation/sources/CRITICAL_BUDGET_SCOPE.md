# Critical square application and the remaining allocation obstruction

2026-12-08. Work over the complex numbers. This is a conditional application
of the actual multiple-of-three receiver theorem, together with an exact
limitation of the earlier fixed-corner construction. It is not a proof of
the full Friedland conjecture or of every assigned square format.

## 1. Definitions and the original Jacobian

Let `a` be odd, `a>=9`, and `m>=a`. Put

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\quad h=m-1,\quad H=m^2-r,
\quad \sigma=r(a+2h)-am^2.
\tag{1}
\]

Thus `0<=sigma<a+2h`, and the exact identity

\[
2hr=aH+\sigma                                      \tag{2}
\]

will be used below. The derivative of the original tensor parametrization

\[
\Phi_r((x_i,y_i,z_i)_i)=\sum_{i=1}^r x_i\otimes y_i\otimes z_i
\]

has image the sum of the three actual arms

\[
A\otimes y_i\otimes z_i+
x_i\otimes B\otimes z_i+
x_i\otimes y_i\otimes C.
\tag{3}
\]

Showing that this image is all of `A tensor B tensor C` proves dominance;
the usual parameter-dimension bound then gives generic rank exactly `r`.
All statements below concern these actual factor maps.

## 2. An all-width sufficient condition

Define

\[
p=(a-3)/2,\qquad
\nu=\left\lceil\frac{H}{h}\right\rceil,\qquad
q=\left\lceil\frac{H}{2h}\right\rceil.             \tag{4}
\]

**Proposition.** For all the parameters in (1),

\[
\boxed{3q+p\nu\le r}                              \tag{5}
\]

is sufficient for the original critical Jacobian to be surjective.
There is no upper bound on `m/a` in this statement. Condition (5) is
retained as a condition, not asserted for all formats.

### Range checks

First `r>=3m`. Indeed

\[
(a-6)m\ge a(a-6)\ge3a-6
\]

for `a>=9`, since `a^2-9a+6>=6` at `a=9` and increases thereafter.
This gives `am/(a+2m-2)>=3`.

Also `r<=m^2-2h`, because

\[
(m^2-2h)(a+2h)-am^2=2h(m^2-a-2h)\ge0,
\]

and the right comparison bound is an integer. Consequently `nu>=2`.
The inequality `r>=m` gives `H<=mh`, hence `nu<=m`.
Finally

\[
1\le q\le\lfloor m/2\rfloor:                    \tag{6}
\]

for even `m` use `H<=mh`; for odd `m` use
`r>=2m-1`, or `H<=(m-1)h`.
Thus the exact pair theorem applies at own count `nu`, and the
multiple-of-three theorem applies at own count `3q` with both long
dimensions equal to `m`. Each chosen own count is at most `r`.

### Actual assembly

Split the first factor into one 3-dimensional subspace and `p`
2-dimensional subspaces. Give the triple block `3q` own labels and
each pair block `nu` own labels. A label belonging to another first
block contributes an actual first-only arm to the block under
consideration. The resulting conormal dimensions are

\[
\begin{aligned}
f_3(m,m,3q,r-3q)
 &= [3H-2h(3q)]_+=0,\\
f_2(m,m,\nu,r-\nu)
 &= [2H-2h\nu]_+=0.
\end{aligned}                                                   \tag{7}
\]

For the pair formula the own first-factor slopes may all be distinct.
It is the singleton-cluster case of the retained repeated-slope pair
lemma, equivalently the earlier exact pair result.

Each full-rank condition is a nonempty open in the same affine space
of actual long factors and supported own first factors. Its nonzero
minor can be pulled back to that space; the product of the finitely
many minors is nonzero. Thus all block conditions coexist. No
independence of abstract normal planes is being assumed.

If (5) is strict, initially give each unused label first factor zero
and retain its two arbitrary long factors. Its derivative contributes
exactly the first arm in (3), as counted in (7). This is a legitimate
polynomial-Jacobian specialization. A nonzero full minor stays
nonzero on a nonempty open where all first factors are nonzero.
Therefore the specialization proves the required ordinary full
tangent statement, rather than a theorem about zero projective points.

### Eliminating the choice of pair/triple counts for this particular rule

The two rounded quantities satisfy

\[
\delta=2q-\nu\in\{0,1\}.
\]

If `a=3G+2D`, with `G>=1`, and every triple uses `3q` labels while
every pair uses `nu`, the cost is

\[
3Gq+D\nu=aq-D\delta.                             \tag{8}
\]

For odd `a`, the largest possible `D` is `p=(a-3)/2`, attained at
`G=1`. Therefore (5), equivalently

\[
\boxed{aq-p\delta\le r},                         \tag{9}
\]

is exactly the best budget condition among decompositions using
these prescribed local own counts. It is not necessary for other
local own counts, mixed-arm transfers, or the original tensor problem.

In particular, if `a` divides `r`, write `r=aN`. Identity (2) gives
`H/(2h)=N-sigma/(2ha)<=N`, so `q<=N` and `nu<=2N`.
Thus (5) holds automatically. This is an all-width divisible-count
consequence of the proved local theorem; no literature-priority claim
is made for this consequence.

## 3. Why the fixed odd corner alone cannot close the assigned range

Consider instead the earlier odd-width corner theorem at

\[
T=3(m-1)/2
\]

and a decomposition `a=3G+2D`, `G>=1`. A proposed independent
block allocation has cost `GT+D nu`, with `nu>=H/h`.
If this cost is at most `r`, multiplication by `2h` and (2) give

\[
3Gh^2+(a-3G)H\le aH+\sigma,
\quad\text{hence}\quad
3G(r-2m+1)\le\sigma.                              \tag{10}
\]

But `r>=3m`, `G>=1`, and `a<=m` imply

\[
3G(r-2m+1)\ge3m+3>a+2m-3\ge\sigma.
\]

This is impossible. Thus that single corner receiver, paired only
with independently saturated two-dimensional blocks, supplies no
critical allocation for odd `a>=9`, `m>=a` (and odd `m` as required
by the corner theorem). This is an obstruction to that particular
assembly rule, not a defect of a tensor secant variety.

The variable `3q` theorem in Section 2 avoids that fixed-count
obstruction, but its remaining integer condition is still genuine.

## 4. An infinite obstruction to claiming condition (5) universally

There is no need to infer the gap from a finite scan. At `a=9`, use

\[
\frac{9m^2}{2m+7}
=\frac92m-\frac{63}{4}+\frac{441}{4(2m+7)}.        \tag{11}
\]

For every even `m=2k>=218`, the last term lies strictly between
zero and `1/4`. Therefore

\[
r=9k-15,\qquad \nu=2k-3,\qquad q=k-1.
\]

The last two identities follow directly from

\[
\frac{H}{h}=2k-\frac72+\frac{23}{2(2k-1)}.
\]

Consequently `3q+3nu=9k-12=r+3`, and (5) fails.

For every odd `m=2k+1>=219`, similarly

\[
r=9k-11,\quad
\frac{H}{h}=2k-\frac52+\frac6k,\quad
\nu=2k-2,\quad q=k-1,
\]

so `3q+3nu=9k-9=r+2`. Again (5) fails.

These formats may be covered by other retained results; no new
unsolved family or counterexample to Friedland is claimed. The
calculation proves precisely that the present independent-block rule
cannot replace the remaining mixed-arm or collision-transfer argument.

## 5. Dependencies and status

- The actual multiple-of-three theorem is in the companion
  `dependent/GENERAL_MULTIPLE_THREE.md`; its dimensions are an explicit
  application of the Abo--Ottaviani--Peterson partial-secant method.
- Retained exact pair source:
  `Friedland/Research/2026-12-08/optimal-pooling-and-normal-charts/tagged/sources/REPEATED_PAIR_DONORS.md`,
  in its all-singletons case, `t>=2`.
- Original setting: Friedland, *On the generic and typical ranks of
  3-tensors*, arXiv:0805.3777, Conjecture 5.1, and the current assigned
  square-parent reduction recorded in `Friedland/LEDGER.md`.

The results here are paper proofs with independently checked algebra.
They have not been formalized in Lean. All-format point allocation,
actual mixed-arm injectivity, and the original parent remain open.
