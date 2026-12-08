# Nonzero-tail paired nu3 reduction and its precise remaining obligation

2026-12-08 JST. This note is a symbolic derivation in characteristic zero.
It does not claim a full-surplus universal nu3 detector theorem, a solution
of the assigned Friedland parent, or a Lean verification. The new paired
family removes the specific homogeneous failure of the frozen zero-E-tail
lift. The accompanying scalar receiver theorem is proved separately in
`GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md`.

## 1. Definitions and the actual equations

Put a=2s+1, h=s+1, rho=s-1, and L=s+1. Assume s>=4. There are a pure
points with first factors forming a basis and long factors

    y_i=(1,t_i,Y_i),  z_i=(1,t_i^2,Z_i).

The nonzero nodes have distinct values and distinct squares. The two core
spaces have rho reserved coordinates and two special coordinates denoted
0=star and 1=E. Use the following **actual pure tails**:

    Y_reserved = (t^(s+1),...,t^(2s-1)),  Y_0=t^3, Y_1=t^2;
    Z_reserved = (t^3,...,t^(s+1)),       Z_0=t,   Z_1=t^(s+2).

In particular both new E tails are nonzero. The E tail in Y is not a
linear combination of its first two head coordinates and its old tails;
the same holds for the new Z tail. This is not a change of core
coordinates that reduces to the old zero-tail construction.

For a scalar core bilinear form F_i, the exact strip representation is

    H_i(y,z)=F_i(y'-y_0Y_i,z'-z_0Z_i)
      +(y_1-t_i y_0)p_i(z'-z_0Z_i)
      +(z_1-t_i^2 z_0)q_i(y'-y_0Y_i)
      +c_i(y_1-t_i y_0)(z_1-t_i^2 z_0).

This is the frozen representation in
`../../next_round/geometry/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`,
Sections 2 and 5, original Git blob
`4de8cff192e6416b8e4f0ffe8ad3154809bb13c4`.
For j!=i the remaining pure radial equation, after clearing denominators,
is

    (t_j-t_i)p_i(Z_j-Z_i)
      +(t_j^2-t_i^2)q_i(Y_j-Y_i)
      +(t_j-t_i)(t_j^2-t_i^2)c_i
      =-F_i(Y_j-Y_i,Z_j-Z_i).                         (1)

All mixed core tangents are retained. They are not replaced by freely
chosen residual functionals.

## 2. Exact radial elimination with the new tails

Fix i, write t=t_i, and let D_t f(T)=(f(T)-f(t))/(T-t). Dividing (1)
by (t_j-t)^2 gives

    p_i(D_t Z(T))+(T+t)q_i(D_t Y(T))+(T+t)c_i
      =-F_i(D_t Y(T),D_t Z(T)),  T=t_j.               (2)

The reserved strip and corner columns consist of

    T+t;
    D_t T^r,                  r=3,...,s+1;
    (T+t)D_t T^r,            r=s+1,...,2s-1.

Their distinct leading degrees are 1,...,2s-1. They are independent in
the 2s-dimensional space of polynomials of degree at most 2s-1, and
evaluation at the 2s other nodes is an isomorphism. Their annihilator is
the functional ell_t normalized by ell_t(1)=1. Direct successive
substitution gives

    ell_t(T^0)=1, ell_t(T)=-t;
    ell_t(T^m)=0,                          2<=m<=s;
    ell_t(T^m)=(-1)^(m-s-1)t^m,             s+1<=m<=2s-1.       (3)

For example the Z columns force the zero range, and the Y columns then
give the alternating recurrence beginning ell_t(T^(s+1))=t^(s+1).
For the four special strip columns, (3) gives, respectively,

    ell_t(D_t T)=1,
    ell_t(D_t T^(s+2))=t^(s+1),
    ell_t((T+t)D_t T^3)=-t^3,
    ell_t((T+t)D_t T^2)=-t^2.                       (4)

Let Q_i(T)=product_{j!=i}(T-t_j). When the right side of (2) has degree
greater than 2s-1, reduce it modulo Q_i before applying ell_t. Define

    g_i(F)=ell_(t_i)(F_i(D_(t_i)Y(T),D_(t_i)Z(T)) mod Q_i(T)). (5)

This definition includes interpolation overflow exactly. No claimed
monomial formula is being used outside its valid range.

Write p_e=(p_i(e))_i and q_e=(q_i(e))_i, and D=diag(t_i). Equations
(2)--(5) prove the exact remaining radial relation

    p_0+D^L p_1-D^3 q_0-D^2 q_1=-g(F).               (6)

Since the coefficient of p_0 is the identity, the full radial system has
rank a(a-1) and leaves 3a homogeneous strip variables. This is an exact
calculation with the original radial equations.

## 3. Paired mixed points and the quotient detector

Choose u independent first rows x_j, collected in X. Use the following
2u actual mixed points:

    (x_j,e_0,e_0), (x_j,e_1,e_1),  j=1,...,u.         (7)

The mixed long support consists of the same two lines in every head.
The surplus is

    gamma=4(2u)-3a=8u-3a.

For e=0,1 put

    (c_e(F))_i=F_i(Y_i,e_e),
    (b_e(F))_i=F_i(e_e,Z_i).

The four mixed head equations for each actual point in (7) are exactly

    Xp_e=0,     XDp_e=-Xc_e(F);
    Xq_e=0,    XD^2q_e=-Xb_e(F).                     (8)

Both core-tail corrections are present. They disappear only on particular
reserved tensor sectors where the contractions themselves vanish.

Assume P=[X;XD] and Q=[X;XD^2] have row rank 2u. Let Kp=ker P and
Kq=ker Q. Choose any particular solutions p_e^0,q_e^0 of (8). Define

    R: Kp direct_sum Kp direct_sum Kq direct_sum Kq -> C^a,
    R(v_0,v_1,w_0,w_1)=v_0+D^L v_1-D^3 w_0-D^2 w_1.       (9)

Then:

* The actual homogeneous head map is injective if and only if R is
  injective.
* If it is injective, im R has dimension 4(a-2u)=a-gamma, and the actual
  residual space is canonically the gamma-dimensional quotient C^a/im R.
* The residual column of F is the quotient class

    [g(F)+p_0^0+D^L p_1^0-D^3q_0^0-D^2q_1^0].        (10)

Changing particular solutions changes the expression inside brackets by
an element of im R. Thus (10) is well defined.

This is the useful replacement for the old two separate E-strip square
matrices. The new E variables genuinely couple to the star variables
through D^L and D^2 in (6).

## 4. Reserved scalar inputs and the exact scope of the receiver theorem

For F_i=alpha_i beta chi with beta,chi both reserved, the corrections in
(8) vanish. If beta has tail T^(s+1+b), chi has tail T^l, and

    b>=0, l>=4, b+l<=s,

the inherited divided-difference calculation, or a direct substitution
in (3), gives

    g(F)=c(b,l) D^n alpha,
    n=s+b+l-1=L+b+l-2,
    c(b,l)=floor((l+(b mod 2))/2)-1 >0.               (11)

Consequently n>=L+2. The scalar receiver proved in the companion note
is an actual detector for every input to which (11) applies.

The largest possible degree in this no-overflow calculation is 2s-1.
There are only s-3 consecutive nonzero degrees beginning at L+2. A
Ferrers projection with more than s-3 cells is not covered merely by
the local receiver theorem. Formula (5), not (11), is then the required
actual response. In particular it would be incorrect to infer a full
nu3 universal cap 5a/9 from the new surplus-5 receiver.

## 5. The common first reserve and the finite fixed-plane classification

Let U=span{x_j} in the first primal space and W=ann(U), of dimension
delta=a-u. If delta>=gamma, the paired family has a common first reserve
large enough for the usual small-plane fixed-point reduction. The
inequality is equivalent to

    9u<=4a, or gamma<=5a/9.                          (12)

The first core arms impose F(A,e_0,e_0)=F(A,e_1,e_1)=0. Inside
W tensor B* tensor C*, the mixed long-arm conditions are automatic, so
the two corresponding special diagonal coordinate sectors are excluded.

For precision, the connected solvable stabilizer used here has:

* a triangular group on W and first-space unipotents sending each first
  covector outside W to an arbitrary covector in W;
* in each long dual space, a triangular group on the rho-dimensional
  reserved subspace, independent scaling of e_0^*,e_1^*, and unipotents
  adding arbitrary reserved covectors to either special covector.

These transformations preserve the individual mixed long lines and the
mixed tangent span. If an invariant d-plane, d<=gamma<=delta, contained
a component outside W, the first unipotents would generate delta
independent reserved first covectors with that same long component,
in addition to a vector outside W. Its dimension would be at least
delta+1, a contradiction. Thus it lies inside W tensor B* tensor C*.

The independent diagonal tori have distinct weights on coordinate tensor
lines. Therefore every fixed plane is a coordinate plane. Its coordinate
set is a lower ideal in the product of:

1. the chain of delta first-reserve coordinates;
2. a chain of rho B-reserved coordinates below two incomparable special
   B coordinates;
3. the analogous C poset.

The cells (B=e_0,C=e_0) and (B=e_1,C=e_1) are excluded by the first
core arms. This is a finite coordinate-ideal classification; there is no
continuous family of unidentified special-line subspaces.

If d<=gamma<2rho+1, every special cell has first index zero and the
opposite long index zero: increasing either index forces at least
2rho+2 cells in its lower closure. A B-special cell and a C-special cell
together force at least 2rho+1 cells, so cannot coexist. Up to exchanging
the two long factors, there are zero, one, or two special cells,

    (0,e_0,0), (0,e_1,0),

together with a reserved lower ideal. If there is a special cell, that
reserved ideal contains the complete rho-cell B row at first index zero
and C index zero. Exchanging the two long factors preserves the actual
paired mixed points, so it is allowed for this classification.

This paragraph classifies the fixed planes; it does not claim they have
all been detected. The standard projective fixed-point argument still
requires the detector condition on every one of these planes.

## 6. Isolated special source columns, including the core-tail cancellation

Choose the reserved C coordinate C0 with pure tail T^l, where
3<=l<=s-1. Let alpha belong to W. For B-special tensor alpha e_e^* C0,
direct substitution in (3) gives

    g=-D^(l+1)alpha for e=0,
    g=-D^l alpha     for e=1.                        (13)

The only nonzero mixed correction is b_e=D^l alpha. Replace the
corresponding q_e by qbar_e=q_e+D^(l-2)alpha. In the new variables
the radial relation is homogeneous and the only forcing is

    Xqbar_e=XD^(l-2)alpha,  XD^2 qbar_e=0.             (14)

The cancellation in (13)--(14) uses the actual core-tail correction;
omitting it gives the wrong source.

For l=3, the map XD:W->C^u is onto because [X;XD] has rank 2u. For
l=4, which in this displayed range requires s>=5, the map XD^2 is onto
for the same reason using Q. Hence the images
of the isolated star and E source maps in the quotient are respectively

    pi D^3 ker(XD^2)=pi D W,
    pi D^2 ker(XD^2)=pi W.                           (15)

The five-slice geometric receiver has nonzero one-dimensional images for
both maps, as checked symbolically in the companion note. Thus it can
detect either isolated special source. For l=3 their scaling weights are
4 and 3; for l=4 they are 5 and 4.

This **does not** prove detection of the complete fixed stripe plane.
Such a plane also contains a rho-cell reserved row, already larger than
the old s-3 projection allowance. Moreover choosing l=3 makes some
ordinary reserved scalar coefficients zero. Choosing l=4 avoids that
immediate alternating zero pattern but does not remove interpolation
overflow. This distinction is essential.

## 7. What is proved, and what remains

Proved here: an actual nonzero-tail nu3 reduction, a genuine homogeneous
coupling mechanism, an exact finite classification for the paired mixed
support, and the correct isolated special source maps. The companion
note proves uniform 5-, 7-, and 9-slice scalar receivers and all their
local first-index multiplicity patterns. These statements hold for all
global integer L>=5, not just a finite rank sample.

The remaining full-surplus obligation is to show that actual responses
(5), with the needed coordinate choices, simultaneously detect every
reserved fixed ideal and every accompanying reserved stripe row beyond
the old projection range. Scalar receiver admissibility alone does not
give this. Only after that step would fixed-ambient openness and the
frozen cross-head reconstruction yield an enlarged opposite-parity
critical-rank tail.

## Sources and provenance

* Raw actual model: frozen `next_round/geometry/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`,
  original Git blob `4de8cff192e6416b8e4f0ffe8ad3154809bb13c4`.
* Previous star coefficient and zero-E-tail lift:
  `next_round/geometry/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`,
  original Git blob `52fb2523512efc953fce06af485ef3be0426ccae`.
* Construction-specific failure being repaired:
  `round3/geometry/NU3_TRANSFER_LIMITS.md`, SHA256
  `7770b597808381e515b479e42016bddfb2421d4227f4d7278b9daaa2a677c0be`.
* Literal independent control in this directory:
  `experiment_pair_gadget.py` and `PAIR_GADGET_EXPERIMENT.json`.
  Its finite controls are not used to extrapolate the symbolic theorems.

