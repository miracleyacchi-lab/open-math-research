# General auxiliary growth and the exact obstruction to retaining a full face

2026-12-08. This note extends the actual growth tile, then states a
general obstruction to using a full old tensor face as an unchanged
seed at a critical point count. The completed core proof is unchanged.
Neither statement proves the full Friedland conjecture.

## 1. The growth tile works for every third dimension

Retain the notation and supported full labels of `PROOF.md`,
but let the third space have arbitrary dimension `nu>=2`.
There are `g` first-plane groups, one pure full point per group,
and `g` mixed full points whose allowed supports contain a
perfect matching to the groups. There are `q` C-only pairs
per group and `E` shared first-arm-only labels.

**General growth theorem.** Full span is preserved under

\[
\boxed{B\mapsto B+2,\qquad q\mapsto q+2,
\qquad E\mapsto E+(\nu-2).}
\tag{1}
\]

Use the same new B basis `f_0,f_1` and C-only pairs
`u_1 tensor f_0`, `(-u_0+u_1) tensor f_1` in each group.
The old pure and matched mixed B-arms use third factors
`e_0,e_1`. For **each** `j=2,...,nu-1`, add one actual
external label `(y,z)=(f_0+f_1,e_j)`. This is `nu-2` labels
globally, not `nu-2` independently chosen labels per group.

The conormal has the row form
`w_0 tensor f_0^* tensor eta_0 + w_1 tensor f_1^* tensor eta_1`,
with `w_0=(1,0),w_1=(1,1)`. The pure arm kills both values
at `e_0`; the matched mixed arm kills both values at `e_1`.
Each added external label kills both values at its `e_j`
because `w_0,w_1` are independent. Hence the conormal vanishes.
The case `nu=2` has no new external labels and the same proof.

The added dimensions are exactly

\[
4g\nu=2g\nu+4g+2g(\nu-2),
\tag{2}
\]

from new C-only arms, old full-point B-arms, and new first arms,
respectively. The old/new minor product on the same actual
factor space is exactly the argument in Section 1 of `PROOF.md`;
it keeps all old full-point first and third factors shared.

If `q=B-1`, the dimension budget of this auxiliary system is
perfect precisely when

\[
2E=(\nu-2)B-\nu+4-4g.
\tag{3}
\]

Growth (1) preserves this identity. This is an auxiliary-system
statement: its C-only and first-only labels still need an actual
interpretation in any proposed global tensor construction.

## 2. A universal obstruction for an unchanged full old face

Let the original dimensions be positive integers `(A,B,C)`,
and let `r` actual full tangent points span

\[
W_0=\mathbb C^A\otimes\mathbb C^B\otimes\mathbb C^C.
\]

Enlarge the second space to `B_0 direct-sum F`, with
`dim B_0=B`, `dim F=h>=1`, keeping all `r` old B factors in
`B_0`. Add `K>=0` new full points. The new points may have
arbitrary B factors in the enlarged space, including old and
new components. Write `V` for the resulting tangent span.

Put

\[
\begin{aligned}
\sigma&=r(A+B+C-2)-ABC,\\
\sigma'&=(r+K)(A+B+C+h-2)-A(B+h)C.
\end{aligned}
\tag{4}
\]

Old full span implies `sigma>=0`.

**Full-face obstruction.** Every such configuration satisfies

\[
\boxed{\operatorname{codim}V\ge
[KB+\sigma-\sigma']_+.}
\tag{5}
\]

Proof. The old face `W_0` is contained in `V`. Project modulo
it onto `C^A tensor F tensor C^C`. For each old point
`(x_i,y_i,z_i)`, only its B-arm survives, as

\[
x_i\otimes F\otimes z_i.
\tag{6}
\]

All `r` old points contribute at most `hr` dimensions.
For a new point `(u_j,v_j,w_j)`, its projected three arms
are exactly the full tangent contributions at

\[
(u_j,\pi_F(v_j),w_j)\in\mathbb C^A\otimes F\otimes\mathbb C^C.
\tag{7}
\]

Their dimension is at most `A+C+h-2`. This bound also holds
if some projected factor is zero. Thus the quotient span has
dimension at most `hr+K(A+C+h-2)` in dimension `hAC`.
The exact signed identity

\[
hAC-hr-K(A+C+h-2)=KB+\sigma-\sigma'
\tag{8}
\]

proves (5). The old components of the new B factors have
disappeared under the projection and cannot alter this bound.

In particular, if the enlarged target has **perfect budget**
`sigma'=0` and `K>0`, then

\[
\operatorname{codim}V\ge KB+\sigma>0.
\tag{9}
\]

No choice of shared factors can complete this extension.
This includes perfect-to-perfect critical extensions and is
valid for every positive width increment `h`, not just two.
The enlarged format itself may of course have full expected
generic rank with a different point configuration.

The loss `KB` has a direct meaning: each new point has `B`
old B-direction variations whose images already lie in the
spanned old face. A perfect global parameter count cannot
pay for this overlap.

## 3. Width two has an exact maximum from the retained pair theorem

Assume `A,C>=2`, take `h=2`, and let `p=min(A,C)`, `q=max(A,C)`.
After permuting
the projected factor order, (6) gives exactly `r` first-only
arms in a `2 by p by q` system, and (7) gives `K` full own
tangents. All its factors are the actual old or new factors.

Use the notation of the retained
[exact pair theorem](../../../2026-12-07/exact-pair-rectangular/PROOF.md):
`f_2(p,q,t,E)` is its exact generic conormal dimension with
`t` full own points and `E` external first-arm-only points.
Then the exact generic codimension of the enlarged span,
on the nonempty open where the old points span their face, is

\[
\boxed{\operatorname{codim}_{\rm gen}V=f_2(p,q,K,E=r).}
\tag{10}
\]

The last argument is the **external count r**, not the total
local label count `K+r`. This distinction matters when using
the fixed-total notation of the allocation manuscript.
The generic statement allows the old witnesses themselves to
vary on their full-span open; it does not assert optimal
quotient rank for every particular fixed old witness.

To justify attainability, the old full-face minor and the
exact local pair minor are separately nonzero polynomials.
The projection from the old parameter product onto all old
`x_i,z_i` is surjective; the new projected B factors and
new `x,z` are free. Both minors therefore pull back to the
same actual parameter space, and their product is nonzero.
At that tuple the old face is full and the quotient attains
the exact pair rank. This establishes (10), rather than
merely an expected-dimension estimate.

In the particularly useful range `2<=K<=p`, the pair theorem
reduces (10) to

\[
\boxed{\operatorname{codim}_{\rm gen}V
=[2AC-K(A+C)-2r]_+
=[KB+\sigma-\sigma']_+.}
\tag{11}
\]

Thus the budget obstruction is sharp in this range. The
zero/one-own and overmarked cases are exactly the other
branches of the retained pair theorem; (11) must not be
substituted for those branches.

For example, a perfect `6 by 8 by 6` full face uses `r=16`.
The `6 by 10 by 6` target has perfect count 18, so `K=2`.
Every unchanged-face extension has conormal dimension at
least `2*8=16`, and (11) attains exactly 16 generically.
This is a failure of that extension mechanism, not a claim
of defectivity of either format.

## 4. Scope for the global problem

The general auxiliary growth theorem in Section 1 remains
valid. Its cluster application grows a **partial local system**
and uses actual full labels from other clusters as its
external first-only labels. It is not an extension of a full
old tensor face by `K` original points, so (5) does not
contradict the completed core construction.

Likewise, the concurrent
[one-sided seed-descent method](../../one-sided-seed-descent/PROOF.md) changes
first subspaces while splitting another factor; it does not
retain the full old face specified in Section 2. No failure
of that different construction is inferred from (5).

What (5) rules out is a universal argument that keeps a full
old face, appends points, and relies on the critical parameter
count alone. Controlled movement of old points out of that
face, or a decomposition into partial systems with different
shared-arm allocations, is outside this obstruction and
requires its own actual-factor proof. No general closure of
all critical formats follows from the growth tile alone.
