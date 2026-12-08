# Independent audit of half-arm interpolation

2026-12-08 JST. Reviewed `actual-two-block-completion/pencil/PROOF.md`,
including its sequential-rank and full-image corollary.

Audited SHA256:
`6df28d0d217fa3a4dbc0941584c0342336b7e44eae3c3ff03bcba645edb2bc50`.

**Conclusion:** no mathematical gap was found in the general half-arm
formula, its all-parity construction, its passage to actual generic
factors, the one-column line witness, or the subsequent two-block proof.
No file outside this review directory was edited for this audit.

## 1. Identification and bounds

With b<=t<c, independent own C factors, spanning own B factors, and
distinct first directions, every own C column vanishes. Thus the
conormal after the distinguished C-half-arm is genuinely

    R_0 tensor (C/Z)^*,  dim R_0=[2b-t-1]_+.

This identification is used only on that actual open. Put n=2b-t,
q=c-t and d=n-1. For n>=3 the distinguished radial arm gives at most
one condition, since its contraction in x_0 is already zero, while
each other external radial gives at most two. This proves the stated
lower bound [dq-2E+1]_+. For n=2, every radial map on the one-dimensional
R_0 has rank at most one, giving [q-E]_+. For n<=1, generic R_0 is zero.

## 2. Formal row witness and all prefixes

The coordinate row construction has exactly

    (d-1)+2(b-d)=2b-d-1=t

own row constraints, plus the distinguished half-arm constraint. Their
annihilator is exactly the displayed d-dimensional sum of independent
coordinate rows. The shared radial evaluation kills cell (0,0).

For even d, all other columns are paired internally. In the distinguished
column, d-2 cells can be paired and one remains. There are dq/2-1
double-condition ordinary probes followed by one single-condition probe.
This gives every prefix rank min(2(E-1),dq-1) after the shared condition.

For odd d>=3, the distinguished column's d-1 remaining cells pair
internally. Each other column leaves a cell in row 1 or row 2,
alternately. Consecutive leftover columns have different remaining rows.
A cross-column probe therefore sees its two desired cells plus two
cross cells already killed by earlier probes. The two remaining first
covector lines are independent, so that probe adds two conditions.
There is at most one final single cell. Again every prefix has the
claimed rank. This includes q=1 and both parities of q.

For d=1, successive coordinate columns give one condition each,
including the distinguished label, and produce [q-E]_+ exactly.

## 3. Why the degenerate own B span is not a gap

At the displayed row witness, the own B vectors omit row zero.
Consequently the full actual conormal must NOT be identified with that
quotient there. The proof correctly avoids doing this.

Instead, keep independent own C factors fixed and form the formal
quotient constraint matrix in its full 2bq coordinates. All its entries
are polynomials in actual own factors, the distinguished pair, and
the remaining probe factors. The row/cell witness proves a maximal
minor of this matrix nonzero. The own-B spanning condition, distinct
first-direction conditions, and ordinary row-rank conditions are
separate nonempty opens on the SAME irreducible parameter space.
Their intersection with that nonzero-minor open is nonempty. Only on
this intersection is the formal quotient identified with the actual
conormal. This is a valid polynomial-open transfer, with no assumption
that arbitrary quotient subspaces are realizable.

For d=2m and E=mq, omit the final single-cell probe and keep the
column supports fixed. All other columns remain full-rank on an open,
and the distinguished column has a one-dimensional kernel. A nonzero
matrix M in that kernel cannot satisfy M(x_0)=0: it would then equal
eta tensor u with eta(x_0)=0; distinct own first directions force
u to annihilate every own B vector, hence u=0. Thus the asserted
nonzero B-evaluation of the line is justified.

## 4. Sequential ranks and full image

For n>=3 put A=nq-2E and B=n+q-3. Before the half-arm, after the
half-arm, and after full promotion, the exact conormal dimensions are

    f=[A]_+,   g=[A-(q-1)]_+,   h=[A-B]_+.

Subtracting gives precisely

    C rank = min(f,q-1),
    B rank on the C kernel = min(g,n-2),
    full rank = min(f,n+q-3).

If q=1, full promotion reaches t+1=c; its conormal is zero, agreeing
with [(n-1)(q-1)-2(E-1)]_+ because E>=1. The n=2 case was correctly
kept separate: full promotion has the one-row exceptional value
[q-E]_+, equal to the half-arm kernel, so the subsequent B rank is zero.

Generically ev_y:R->P^* has rank two when n>=3. Indeed the t own
rank-one vectors project independently into P tensor (B/<y>) because
t<=2b-3<2(b-1); adjoining P tensor y therefore adds two dimensions.
The map ev_x is injective by the same spanning/distinct-direction
argument used for the one-column witness. Thus

    dim ev_x(ker ev_y)=n-2,
    dim ann(Z+<z_0>)=q-1.

The actual full evaluation image is contained in their direct sum.
When f>=n+q-3 its already-proved rank equals that sum's dimension,
which proves the asserted image equality. This is an exact one-block
image theorem, not an assertion of transversality between blocks.

## 5. Two-block application

In the application, the b designated probe labels can be required to
have independent B vectors even though the explicit coordinate probe
witness does not: those vectors are free in the same column-supported
parameter space, so the independence open intersects the proved rank
open. The half-arm line has a nonzero B-evaluation u. The independent
own slopes of the neighboring ordinary pair do not affect that line.
The rational noncontainment expression

    sum_j eta_j*u_j/(gamma-lambda_j)

is nonzero as a rational function because some eta_j*u_j is nonzero
and the lambda_j vary independently. Avoiding its zero set is therefore
legitimate. The final rank condition can be expressed using raw
constraints and quotient evaluations, then intersected with the
ordinary pair's nonzero maximal-minor open. The application does not
assume that its particular column-pile witness already has every other
local generic rank.

The cycle consequence is valid for the stated control family. The
separate `SUPPORT_CAPACITY.md` explains why the same support model
does not extend automatically to all perfect or critical formats.
