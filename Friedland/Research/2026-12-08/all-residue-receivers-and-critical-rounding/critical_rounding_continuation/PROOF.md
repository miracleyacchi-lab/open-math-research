# Exact critical rounding, perfect-format rigidity, and the mixed-label budget

2026-12-08 JST. Work over C. This is an arithmetic and
dimension-obstruction note for the original short first-factor axis.
The retained actual pair theorem and the completed residue receiver
theorems make its independent-block gate an actual sufficient condition
for the original critical tensor rank. It does not prove independence
of shared long arms. The numerical obstruction statements require only
the dimensions of the original arms, not maximal-rank local hypotheses.

## 0. What is inherited and what is added

The no-mixed pair/triple criterion with local minima
`ceil(H/h)` and `ceil(3H/(2h))` already appears in
`sources/OVERMARKED_SQUARE_TILES.md`, subject there to its local range.
The later `sources/RECTANGULAR_REDUCTION.md` removes a local density
restriction for the floor allocation, retaining its mixed-arm gap.
The separate `sources/CRITICAL_BUDGET_SCOPE.md` proves a valid all-width
gate using the larger triple count `3ceil(H/(2h))`, optimizes that
particular rule, and gives infinite failures of that rule.

Moreover, `sources/PRIOR_IDEAL_ALLOCATION_OBSTRUCTION.md`, Section 4,
already proves that ideal pair/triple allocation fails for every odd
`a>=13,m=a^2`, after either distinct axis choice. Thus failure of a
pure-block architecture is not a new observation here.

The additions below are the exact optimizer for the smaller ideal
ceilings, a slack-dependent uniform loss bound with an asymptotically
sharp critical family, complete perfect-budget classification by a
gcd, a general block-dimension obstruction on the a-axis, and an exact
numerical mixed-label gate requiring only four affine integer intervals.
The critical-range lemma below also verifies the hypotheses of the
completed actual local theorems, so the optimized gate no longer has an
unproved local assumption. No claim of literature priority or of newly
covered formats relative to every retained method is made; that coverage
comparison has not been performed. The full original assertion remains
open.

## 1. Definitions and the actual dimension budget

Let a be odd, `a>=9`, `m>=a`, and put

\[
h=m-1,\quad L=2h,\quad
r=\left\lceil\frac{am^2}{a+L}\right\rceil,\quad
H=m^2-r,\quad
\sigma=r(a+L)-am^2.
\]

Then

\[
0\le\sigma<a+L<2L,\qquad
Lr=aH+\sigma.                                      \tag{1}
\]

The second strict inequality follows from `a<=m` and `m>=9`.
Write `lambda=H/L`. For a first-factor block of dimension d with
t pure own labels, all r labels supply actual first-only arms and
the t own labels additionally supply their two long arms. Consequently
its conormal has the unconditional dimension lower bound

\[
[dH-Lt]_+.                                         \tag{2}
\]

The least counts allowed by (2) for dimensions two and three are

\[
t_2=\lceil2\lambda\rceil=\lceil H/h\rceil,
\qquad t_3=\lceil3\lambda\rceil.
\tag{3}
\]

The actual local theorems attain these counts. Their required ranges
and common-factor quantifiers are verified explicitly below; no extra
maximum is needed in (3).

Allow decompositions `a=2D+3G`, `D>=0,G>=1`. In particular D=0 is
allowed when 3 divides a. G must be odd. Set

\[
p=(a-3)/2,\quad d_0=(-a)\bmod3\in\{0,1,2\},\quad
g_0=(a-2d_0)/3,\quad M=\lceil a/3\rceil=d_0+g_0.
\tag{4}
\]

The possible decompositions are exactly
`G=1+2j, D=p-3j`, `0<=j<=(g_0-1)/2`.

### Actual local inputs and the critical-range lemma

The all-singleton case of `sources/REPEATED_PAIR_DONORS.md` gives

\[
f_2(m,m,t,E)=[2m(m-t)-2E]_+,\qquad 2\le t\le m.
\tag{R1}
\]

Here `f_d` is the generic conormal dimension of `t` actual full
tangents and `E` actual first-only arms in dimensions `(d,m,m)`.
The singleton slopes are distinct; its two cluster hypotheses become
`2<=t` and `0<=0`. The multiple-of-three receiver theorem in
`sources/GENERAL_MULTIPLE_THREE.md` gives

\[
f_3(b,c,3n,E)=[3bc-3n(b+c+1)-3E]_+,
\quad n\ge1,\ b,c\ge2n.
\tag{R2}
\]

The completed residue synthesis in
`sources/GENERAL_NONZERO_RESIDUES.md`, using the retained
`sources/ANCHOR_UNIFORM_PROOF.md` and
`sources/POOLING_AND_GROWTH.md`, gives

\[
f_3(b,c,3n+s,E)=[3bc-(3n+s)(b+c+1)-3E]_+,
\quad s\in\{1,2\},\ n\ge2,\ b,c\ge2n+s+2.
\tag{R3}
\]

All three assertions hold for every `E>=0` on nonempty opens of the
specified actual factor spaces. The arithmetic below invokes these
actual-map assertions, not independent generic normal spaces.

**Critical-range lemma.** For every odd `a>=9,m>=a`, both choices
`t_d^- = floor(dH/L)` and `t_d^+ = ceil(dH/L)`, for d=2,3,
lie in the ranges of the actual local inputs above. More precisely,
`2<=t_2^-<=t_2^+<=m` and `r>=t_d^+,t_d^-`. Writing either
triple count as `3n+s`, `0<=s<=2`, one has `n>=3`; if s=0 then
`m>=2n`, and if s=1 or 2 then `m>=2n+s+2`. Thus (R1)--(R3)
apply both at the minimal saturating counts (3) and at their floor
counterparts, with `E=r-t_d^+` or `E=r-t_d^-` respectively.

**Proof.** The critical rank obeys the two useful uniform bounds

\[
\left\lceil\frac{10m-1}{3}\right\rceil\le r
<\frac{m^2+2m}{3}.
\tag{R4}
\]

For the lower bound, the unrounded critical quotient increases with a.
For m>=10, reduce to a=9 and use

\[
27m^2-(10m-1)(2m+7)=7m^2-68m+7>0.
\]

The last polynomial is positive at m=10 and increasing thereafter.
The remaining case m=9 forces a=9 and gives r=30, which also obeys
the lower bound. For the upper bound, a<=m implies

\[
r\le\left\lceil\frac{m^3}{3m-2}\right\rceil
<\frac{m^2+2m}{3},
\]

because the difference between the last displayed real upper bound
and `m^3/(3m-2)` is `4m(m-1)/(3(3m-2))>1` for m>=9.
This proves (R4). In particular `r>=3m`, so `H<=mh` and
`t_2^+<=m`. The upper bound in (R4) gives `3H/L>m`, hence
`t_3^+>m`, `t_3^->=m>=9`, and `H/h>2m/3>=6`. In
particular `t_2^->=2`, and n>=3 for either triple count.

For the remaining width assertions, (R4) gives
`3H<=3m^2-10m+1`. If m=2k, then

\[
L(3k-3)=3m^2-9m+6\ge3H,
\quad\text{so}\quad t_3\le3k-3.
\tag{R5}
\]

If m=2k+1, then

\[
L(3k-2)=3m^2-10m+7\ge3H,
\quad\text{so}\quad t_3\le3k-2.
\tag{R6}
\]

For even m and s=1,2, (R5) forces n<=k-2, giving
`2n+s+2<=m`. For odd m, (R6) gives n<=k-1 when s=1
and n<=k-2 when s=2, again giving that width inequality.
The same upper bounds hold for `t_3^-<=t_3^+`, so the identical
residue argument applies to its own value of s. The s=0 bound
`2n<=m` follows directly from either (R5) or (R6). Finally these
bounds give `t_3^+<3m<=r`; the same is clear for t_2. This proves
every claimed range, including nonnegative E.

Substituting `E=r-t_d` into (R1)--(R3) gives exactly

\[
f_d(m,m,t_d,r-t_d)=[dH-Lt_d]_+=0,\qquad d=2,3.
\tag{R7}
\]

Thus the saturation counts in (3) are actual and minimal throughout
the original range, with no upper bound on m/a. At the floor counts
the same actual formulas give residual dimensions exactly

\[
f_d(m,m,t_d^-,r-t_d^-)=dH-Lt_d^-,\qquad d=2,3.
\tag{R8}
\]

## 2. Exact independent allocation with no search over G

The minimum own-label cost is

\[
\boxed{C_*=
\min\{pt_2+t_3,\ d_0t_2+g_0t_3\}.}\tag{5}
\]

Indeed, increasing G by two decreases D by three and changes the
cost by `2t_3-3t_2`. The cost is affine in j, so an endpoint minimizes
it. This eliminates the group-count choice rather than merely testing
a fixed one-triple allocation.

For a more explicit form write `lambda=n+theta`, `0<=theta<1`.
Then

\[
C_*=an+F_a(\theta),                                \tag{6}
\]

where

| theta | F_a(theta) | A minimizing decomposition |
|---|---:|---|
| 0 | 0 | any |
| `0<theta<=1/3` | M | `(D,G)=(d_0,g_0)` |
| `1/3<theta<=1/2` | `(a+1)/2` | `(D,G)=(p,1)` |
| `1/2<theta<=2/3` | 2M | `(D,G)=(d_0,g_0)` |
| `2/3<theta<1` | a | any |

To check all endpoints, put `s_2=ceil(2theta)` and
`s_3=ceil(3theta)`. The successive nonzero-theta intervals have
`(s_2,s_3)=(1,1),(1,2),(2,2),(2,3)`. Thus `2s_3-3s_2` equals
`-1,1,-2,0`, respectively, proving the table including its endpoint
conventions.

The exact independent budget gate is

\[
\boxed{C_*\le r.}\tag{7}
\]

Necessity for this independent pure-block architecture holds by (2).
Sufficiency for the original critical Jacobian follows from (R7) and
the retained actual pure-block assembly: each local nonzero minor
pulls back to a nonzero polynomial on the common affine space of all
actual long factors and block-supported own first factors. Each local
parameter projection is surjective, so their nonzero polynomial
product supplies a simultaneous choice. If the inequality is strict, the unused
labels may initially have zero first factor and arbitrary long
factors; their original derivatives supply the counted first arms.
A nonzero original Jacobian minor then persists where all first
factors are nonzero, as explained in the retained critical-budget
proof. Therefore (7) is an unconditional sufficient condition for
generic tensor rank r in the stated original range. Its necessity is
only for this particular pure-block architecture, not for that tensor
rank conclusion.

## 3. Slack, an exact loss, and a uniform bound

Let

\[
\Omega_*=LC_*-aH.
\]

This is the minimum sum of the local ceiling wastes
`L ceil(dH/L)-dH`. By (1),

\[
\boxed{C_*-r=(\Omega_*-\sigma)/L,\qquad
C_*\le r\Longleftrightarrow\Omega_*\le\sigma.}\tag{8}
\]

The quotient is an integer; no continuous approximation is used.
If `H=Ln+b`, `0<=b<L`, the explicit table gives
`Omega_*=L F_a(b/L)-ab`.

**Uniform loss bound.** The number of labels missing from the
best independent allocation satisfies

\[
\boxed{[C_*-r]_+
\le\max\{0,\ M-1-\lfloor\sigma/L\rfloor\}.}\tag{9}
\]

Use the endpoint with M blocks. For any M real numbers,
`sum ceil(x_i)<=ceil(sum x_i)+M-1`. Here their sum is
`a lambda=r-sigma/L`, so its ceiling is
`r-floor(sigma/L)`. Taking the better endpoint proves (9).
Since sigma<2L, the floor in (9) is either zero or one.

### The coefficient 1/3 is unavoidable for actual critical budgets

For any integer j>=0 set

\[
u=6j+5,\quad v=10j+9,\quad a=uv+2,
\quad m=\frac{a(u^2-1)+2}{2},\quad
r=\left(\frac{au-v}{2}\right)^2.
\tag{10}
\]

All these quantities are integers, a is odd, and m>=a. Also
`m=u(au-v)/2` and `a+2m-2=au^2`, so r is the exact critical
quotient and sigma=0. Both u and v have the same residue modulo 4,
whence a=3 modulo 4. The residue of r modulo a is

\[
s=\frac{v^2+a}{4},\qquad \frac{2a}{3}<s<a.
\]

For the lower inequality, `3v^2-5a=2v-10>0`, using
`3v-5u=2`; the upper follows from v<3u and a=uv+2.
Thus the last interval of (6) applies and gives

\[
\boxed{C_*-r=a-s=20j^2+33j+15,\qquad
a=60j^2+104j+47.}\tag{11}
\]

The ratio of this deficit to a tends to 1/3. Therefore no bound
with a smaller leading linear coefficient can hold for all original
critical formats under this independent allocation model. At j=0,
`(a,m,r)=(47,565,12769)` attains the integer bound M-1=15.
These are construction-budget obstructions, not tensor-rank
counterexamples or assertions that other methods do not cover them.

## 4. Exact perfect-budget classification

Assume sigma=0. Then `lambda=r/a`. For any pure-block partition
`a=sum_i d_i`, independent saturation at r requires

\[
\sum_i\left\lceil\frac{d_i r}{a}\right\rceil\le r.
\]

The unrounded sum is exactly r, so the displayed numerical inequality
holds if and only if
**every** `d_i r/a` is an integer. Consequently, for pair/triple
partitions,

\[
\boxed{C_*\le r\Longleftrightarrow a\mid3r.}\tag{12}
\]

If a pair and a triple are both used, divisibility by 2 and 3 forces
`a|r`. A pure-triple partition is available exactly when `3|a`, and
then it only requires `a|3r`. These observations prove both directions
of (12), including D=0.

There is a more intrinsic expression in the original dimensions.
Put `g=gcd(a,h)`, `a=g a_0`, `h=g h_0`, and `D_0=a_0+2h_0`.
The exact critical equation gives `D_0 r=a_0 m^2`. Since a is odd,
`gcd(a_0,D_0)=1`, so `r=a_0 r_0` and `D_0 r_0=m^2`.
Because g divides m-1, it is coprime to m and hence to r_0.
Therefore

\[
\boxed{\gcd(a,r)=\frac{a}{\gcd(a,m-1)}.}\tag{13}
\]

Thus the reduced denominator of r/a is exactly g, and (12) becomes

\[
\boxed{\sigma=0:\quad C_*\le r
\Longleftrightarrow\gcd(a,m-1)\in\{1,3\}.}\tag{14}
\]

More generally, under sigma=0, an arbitrary first-factor partition
can independently saturate without rounding loss only if

\[
\boxed{g\mid d_i\quad\text{for every block dimension }d_i.}\tag{15}
\]

For completeness, all perfect widths at fixed odd a can be specified
without scanning m. The odd integer `D=a+2m-2` must divide
`a(a-2)^2`, and conversely every positive divisor

\[
D\mid a(a-2)^2,\quad D\ge3a-2,
\qquad m=(D-a+2)/2
\tag{16}
\]

gives an allowed perfect width. This follows by reducing
`4am^2=a(D-a+2)^2` modulo D and using that 4 is invertible modulo
the odd D. For such a divisor, g=gcd(a,D).

### A known perfect family obstructing every proper a-axis partition

For every odd a>=5, put

\[
m_0=\frac{(a-1)(a-2)}2,\qquad
r_0=\frac{(a-1)^2(a-2)}4.
\tag{17}
\]

Then `a+2m_0-2=a(a-2)`, sigma=0, and
`m_0-1=a(a-3)/2`, so g=a. Formula (15) rules out **every proper
independently saturated partition of the a-axis**, regardless of
which block dimensions are allowed. Bounded menus such as 2,3,5
cannot remove this obstruction even if all their relevant local
partial formulas are granted.

This family is already covered by the retained
`sources/PRIOR_PERFECT_FAMILY.md`, Section 9: that proof splits a
long m-axis. The present obstruction is explicitly about the
original a-axis; it does not rule out that axis permutation and
does not introduce a new unresolved family.

## 5. Near-perfect rigidity and its exact threshold formula

Write `r=aq+s`, `0<=s<a`, and let `b_d=(ds) mod a` for d=2,3.
Because `d sigma/(aL)<3/a+3/L<=25/48<1`, one has the exact formula

\[
\boxed{t_d=dq+\left\lfloor\frac{ds}{a}\right\rfloor
+\mathbf1_{L b_d>d\sigma},\qquad d=2,3.}\tag{18}
\]

Indeed, after subtracting the displayed integer part the remaining
number is `(L b_d-d sigma)/(aL)`, lying strictly between -1 and 1.
Its ceiling is the indicated zero-or-one term. Thus the two precise
rounding-transition thresholds are `d sigma=L b_d`, with equality
on the lower-count side. Formula (18), followed by the two endpoint
costs (5), gives an exact near-perfect gate for every input.

In particular, define

\[
\eta_a=\begin{cases}1/3,&3\nmid a,\\1/2,&3\mid a.\end{cases}
\]

If `sigma<L eta_a`, every nonzero b_d is at least gcd(a,d), so
`t_d=ceil(dr/a)` for both dimensions. Hence

\[
\boxed{0\le\sigma<L\eta_a:\quad
C_*\le r\Longleftrightarrow a\mid3r.}\tag{19}
\]

Thus small slack does not automatically absorb the rounding losses.
This threshold statement is uniform; no claim is made that every
abstract residue-threshold equality is attained by an original
critical format.

For any menu of dimensions bounded by B, the simpler condition
`sigma<L/B` similarly gives `ceil(dH/L)=ceil(dr/a)` for every
allowed d. In that range an independently saturated partition
requires every block dimension to be a multiple of
`a/gcd(a,r)`. This extends the rigidity beyond the pair/triple menu.

## 6. What one or several mixed labels can do numerically

Reserve k of the r labels as genuinely mixed first-factor labels;
put the other `r-k` labels purely in blocks of dimensions d_i, with
own counts n_i. Count all r actual first arms before adding the
mixed long arms. By (2), the residual dimension is at least

\[
\delta(n) =\sum_i[d_iH-Ln_i]_+.
\]

Each mixed label supplies at most L additional dimensions globally:
its two long arms have dimension at most `2m-1`, and their radial
line is already included in the counted first arm. Therefore
`delta(n)<=Lk` is an unavoidable condition for this specialization.
No independence of mixed-label maps is used in this upper bound.

Define the oversaturation cost

\[
O(n)=\sum_i[Ln_i-d_iH]_+.
\]

Since `sum n_i=r-k`, identity (1) gives

\[
\boxed{\delta(n)=Lk-\sigma+O(n),\qquad
\delta(n)\le Lk\Longleftrightarrow O(n)\le\sigma.}\tag{20}
\]

This is an exact numerical test, and a necessary geometric test.
Whenever the actual local formulas apply at the chosen own counts,
it computes the partial residual exactly; it still does not prove
that the mixed long arms actually inject into that residual. The
necessary bound (20) holds at every chosen count without invoking
those local formulas.

### Perfect budgets: the exact minimum mixed count in this test

At sigma=0, (20) forces `n_i<=floor(d_i r/a)` for every i. Therefore
the least numerically possible k for a given partition is

\[
k_0=r-\sum_i\left\lfloor\frac{d_i r}{a}\right\rfloor.
\]

For pair/triple partitions the optimum is again an endpoint:

\[
\boxed{k_{\min}=
r-\max\{p\lfloor2r/a\rfloor+\lfloor3r/a\rfloor,
\ d_0\lfloor2r/a\rfloor+g_0\lfloor3r/a\rfloor\}.}\tag{21}
\]

Necessity follows from the floor bounds. Conversely, when k>=k_0,
nonnegative pure counts of total r-k can be distributed under those
floor bounds, and their dimension lower bound is exactly Lk.
This converse is only about numerical feasibility.

At the boundary k=k_0, the counts `n_i=floor(d_i r/a)` themselves
attain the available floor total. Since sigma=0, these are exactly
the floor counts in (R8). Thus their actual partial conormal, before
adding the k_0 mixed labels' long arms, has dimension exactly Lk_0
on a common actual-factor open. At an optimizing endpoint this holds
with k_0=k_min. The missing sufficiency is now precisely an actual
full-rank statement for those shared long arms on that residual;
the local floor dimensions are already proved.

For the already-known family (17), `r_0 mod a=(a-1)/2`. Its best
independent ceiling cost is just `r_0+1`, but (21) gives

\[
\boxed{k_{\min}=(a-1)/2-g_0\sim a/6.}\tag{22}
\]

Indeed, the fractional part of r_0/a lies strictly between 1/3 and
1/2, so the floor total is `a floor(r_0/a)+G`, maximized by G=g_0.
For every odd a>=11, (22) is at least two. Thus one shared/mixed
label cannot universally repair even a one-label independent
ceiling deficit. The distinction is imposed by actual total
long-arm dimension, not by an unproved generic independence rule.

## 7. Near-perfect mixed budgets in four affine intervals

Here the remaining numerical choice of G can also be eliminated for
any fixed k. Put

\[
f_d=\lfloor dH/L\rfloor,\quad z_d=dH-Lf_d\in[0,L),
\qquad d=2,3.
\]

A block with z_d>0 has a first extra pure point, beyond f_d,
of oversaturation cost `epsilon_d=L-z_d` in `(0,L)`.
Every later extra point costs L. A block with z_d=0 has no
discounted extra point; its first extra point already costs L.

For `G=1+2j,D=p-3j`, let `F=D f_2+G f_3` and
`q=r-k-F`. The counts of the two discounted point types are D or G
when their z_d is positive, and zero otherwise. Order these types
by `epsilon_1<=epsilon_2`, writing their counts as c_1,c_2.
When a type has zero count its epsilon may be set to L.

The minimum possible O(n) with total pure count r-k is exactly:

| Integer region | O_min |
|---|---|
| `q<=0` | 0 |
| `1<=q<=c_1` | `q epsilon_1` |
| `c_1<q<=c_1+c_2` | `c_1 epsilon_1+(q-c_1)epsilon_2` |
| `q>c_1+c_2` | `c_1 epsilon_1+c_2 epsilon_2+(q-c_1-c_2)L` |

**Proof.** Counts up to the f_d levels have zero oversaturation.
The extra-point marginal costs are the displayed two discounted
types, followed by costs L. Taking the cheapest available marginals
is attainable: every later point in a block costs at least its first
extra point, so no chosen marginal lacks a cheaper prerequisite.
This realizes and minimizes the displayed sums.

Each of q,c_1,c_2 is affine in the integer j. In each of the four
rows, both its region conditions and `O_min<=sigma` are affine
inequalities in j. Intersect them with `0<=j<=(g_0-1)/2`.
There is therefore an exact feasibility test by **at most four
integer intervals**, without enumerating the possible G values.
For an inequality `A+Bj>=0`, use

```
B>0: j>=ceil(-A/B),
B<0: j<=floor(A/(-B)),
B=0: retain all j if A>=0, otherwise reject.
```

Strict region inequalities are converted by subtracting one, because
the quantities are integral. A nonempty resulting interval is
precisely a numerical mixed-budget witness. Applying the test with
k=1 decides whether one mixed label even has sufficient dimension
in some pair/triple allocation; it supplies no automatic geometric
injectivity theorem.

## 8. Resulting reduction and scope

The completed actual local formulas and the critical-range lemma make
(5)--(8) an exact test for the short-axis independent architecture and
an actual sufficient condition for the original critical rank. This
architecture retains the perfect gcd obstruction (14)--(15) and
genuine unbounded deficits (11).
Allowing proper block dimensions of arbitrary sizes does not remove
the a-axis obstruction in (17). A single mixed point does not remove
the dimension obstruction in (22). For a proposed k-point geometric
construction, Section 7 now eliminates all pure pair/triple count
variables from its **numerical** budget test.

The remaining task is an actual simultaneous rank statement for the
shared long-arm maps, or a construction that uses another axis or
retained collision transfers. None is supplied by the ceiling
identities. The already-solved family (17) is explicitly recognized,
and no obstruction here is a counterexample to the original problem.

All source files used for the historical comparison are hash-pinned
in `SOURCE_MANIFEST.json`. Small independent arithmetic controls are
implementation checks of these symbolic formulas, not a parameter
scan establishing them.
