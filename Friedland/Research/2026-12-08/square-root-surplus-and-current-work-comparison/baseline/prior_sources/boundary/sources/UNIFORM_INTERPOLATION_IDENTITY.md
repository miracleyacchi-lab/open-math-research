# Uniform monomial detector identities for the six Borel test planes

2026-12-07. This note proves the symbolic scalar identity needed to turn a fixed finite gadget into actual block detectors in every dimension. It does not by itself supply the finite gadgets or the Borel reduction.

## 1. Actual strip setup and range

Write `a=2s+1`, with `s>=6`, and take core width `h=s` (one free mode) or `h=s+1` (three free modes). Use distinct positive nodes `t_i`, second head slopes `t_i^2`, and the inherited actual monomial tails

```
Z_i = (t_i^3,...,t_i^(s+1); t_i; 0),
Y_i = (t_i^(s+1),...,t_i^(2s-1); t_i^3; 0).
```

The last zero coordinate `E` occurs only for `h=s+1`; the preceding distinguished coordinate is `star`. No `E` coordinate is present when `h=s`.

For the scalar core form `F_i`, the actual radial equations, after multiplying by `t_j+t_i`, have the polynomial right side

`-F_i(D_i Y(X),D_i Z(X))`,

where `D_i X^d=(X^d-t_i^d)/(X-t_i)`. These equations are evaluated at the `2s` nodes `t_j`, `j!=i`. The homogeneous corner and reserved-variable columns are

`X+t_i`, `D_i X^d` for `3<=d<=s+1`, and `(X+t_i)D_i X^d` for `s+1<=d<=2s-1`.

Their distinct leading degrees are `1,...,2s-1`, so they are independent. Evaluation of polynomials of degree at most `2s-1` at the `2s` distinct nodes is an isomorphism. There is a unique functional `ell_i` annihilating these columns and normalized by `ell_i(1)=1`.

## 2. Exact functional values

Put `t=t_i`. Direct induction gives

\[
\ell_i(X^d)=
\begin{cases}
1&d=0,\\
-t&d=1,\\
0&2\le d\le s,\\
(-1)^{d-s-1}t^d&s+1\le d\le2s-1.
\end{cases}
\tag{1}
\]

Indeed `ell_i(X+t)=0` gives degree one. Each `D_i X^d` successively gives the vanishing in degrees `2,...,s`: its constant and linear contributions cancel. The remaining columns give

`ell_i(X^d)+2t ell_i(X^(d-1))+...+2t^(d-1)ell_i(X)+t^d=0`,

for `d=s+1,...,2s-1`; the alternating formula follows by induction. These identities depend on `t_i` and `s`, not on the other nodes, because all relevant polynomials are within the evaluation degree bound.

For a product `D_i X^p D_i X^l`, every coefficient of degree `d` is an integer `c_d` times `t^(p+l-2-d)`, where

`c_d = #{(b,c): 0<=b<p, 0<=c<l, b+c=d}`.

Thus, if `p+l-2<=2s-1`, equation (1) gives

\[
\ell_i(D_iX^pD_iX^l)
=t^{p+l-2}\left(c_0-c_1+
\sum_{d=s+1}^{p+l-2}(-1)^{d-s-1}c_d\right).
\tag{2}
\]

The five pairs needed below are

| `p` | `l` | coefficient in (2) | degree |
|---|---|---:|---|
| `s+1` | `4` | `-1+3-2+1=1` | `s+3` |
| `s+2` | `4` | `-1+4-3+2-1=1` | `s+4` |
| `s+3` | `4` | `-1+4-4+3-2+1=1` | `s+5` |
| `s+1` | `6` | `-1+5-4+3-2+1=2` | `s+5` |
| `s+1` | `5` | `-1+4-3+2-1=1` | `s+4` |

The maximum degree `s+5` is at most `2s-1` because `s>=6`. The selected reserved coordinates all exist: `s+3<=2s-1` and `6<=s+1`.

## 3. Three reserved covectors in each long factor

Let `beta_0,beta_1,beta_2` select the `Y` powers `s+1,s+2,s+3`, and let `chi_0,chi_1,chi_2` select the `Z` powers `4,6,5`, in that order. Let `alpha` be any covector in the first factor. For `F=alpha tensor beta_0 tensor chi_0`, the inhomogeneous starred relation is

`q_i(star)=t_i^(-3)p_i(star)+alpha_i t_i^s`.

Here `alpha_i=alpha(X_i)` in the actual pure first basis. The sign follows from applying `ell_i` to the radial equation: its two starred coefficients are `1` and `-t_i^3`, while its right side is minus the value in (2).

Replacing one long covector changes only the indicated inhomogeneous term:

| Core tensor | Inhomogeneous term in `q_i(star)` |
|---|---|
| `alpha beta_0 chi_0` | `alpha_i t_i^s` |
| `alpha beta_1 chi_0` | `alpha_i t_i^(s+1)` |
| `alpha beta_2 chi_0` | `alpha_i t_i^(s+2)` |
| `alpha beta_0 chi_1` | `2 alpha_i t_i^(s+2)` |
| `alpha beta_0 chi_2` | `alpha_i t_i^(s+1)` |

All mixed long vectors in the finite gadget are in `span(star,E)` (or `span(star)` when there is no `E`), so both reserved covectors vanish on them. Therefore the exact mixed-head core-tail corrections `F_i(Y_i,z_l)` and `F_i(y_l,Z_i)` vanish for these five tensors. This vanishing is a checked specialization, not an omission from the general equations.

## 4. Exact finite matrices

Let the columns `x_l` of an `a_0 by k_0` matrix `X` be the actual mixed first vectors, and let `y_l=(y_l*,y_lE)`, `z_l=(z_l*,z_lE)`. For `nu=3` put the free variables in the order `v_i=p_i(star),p_i(E),q_i(E)`. The four rows for mark `l` have coefficients

\[
\begin{array}{c|ccc}
&v_i&p_i(E)&q_i(E)\\\hline
1&x_{il}z_l^*&x_{il}z_{lE}&0\\
2&x_{il}t_i z_l^*&x_{il}t_i z_{lE}&0\\
3&x_{il}t_i^{-3}y_l^*&0&x_{il}y_{lE}\\
4&x_{il}t_i^{-1}y_l^*&0&x_{il}t_i^2y_{lE}.
\end{array}
\tag{3}
\]

For `nu=1` omit the last two variable columns and take `y_l*=z_l*=1`.

Let `H` be this homogeneous matrix. Suppose its column rank is `a_0 nu` and it has exactly three surplus rows. Let `L` be any full-row-rank three-row matrix with `L H=0`. Define `E` (here a matrix, not the extra coordinate) of size `4k_0 by a_0` by

`E_(4l+0,i)=E_(4l+1,i)=0`,
`E_(4l+2,i)=x_il y_l*`,
`E_(4l+3,i)=x_il t_i^2 y_l*`,

and put `B=L E`. Up to an irrelevant common sign, the actual Schur evaluations for the base tensor are

`B diag(t_i^s) alpha`.

Choose three independent covectors `alpha_0,alpha_1,alpha_2` with `X^T alpha_j=0`. All six Borel test planes lie in the mixed core conormal. Their Schur determinants reduce to four finite families:

1. `det(B diag(t^s) [alpha_0,alpha_1,alpha_2])` (AA);
2. `det(B diag(t^s) [alpha_0,t alpha_0,t^2 alpha_0])` (BB; CC and BC differ only by permutation and a factor of two);
3. `det(B diag(t^s) [alpha_0,alpha_1,t alpha_0])` (AB);
4. `det(B diag(t^s) [alpha_0,alpha_1,t^2 alpha_0])` (AC, with a further nonzero factor of two).

The six types are respectively `AA,BB,CC,AB,AC,BC`; no tensor with both nonzero long-coordinate offsets is required.

## 5. Dimension padding

For `nu=3`, a base gadget with `a_0=15,k_0=12` may be padded by one four-slice/three-mark homogeneous border gadget for each increase `s -> s+2`, hence `a -> a+4,h -> h+2,k -> k+3`. For `nu=1`, a base `a_0=13,k_0=4` may be padded by a four-slice/one-star-mark gadget for the same `s -> s+2`, hence `k -> k+1`. All new first mixed vectors have support only on the new slices. Extend the three `alpha_j` by zero there, and choose distinct positive new nodes different from the base nodes.

The homogeneous mixed-head matrix is a direct sum of the base matrix and square invertible padding matrices after radial elimination. The detector right sides vanish in every padded slice, because all `alpha_j` vanish there. Therefore the three surplus rows and their six-plane evaluations are exactly the base ones. The uniform polynomial identity above applies in the full `a=2s+1`-slice radial system, so adding nodes causes no hidden interpolation change.

The padded marks remain inside the same three fixed kernel intersections. The independent-first-mark and exact-core-rank conditions may be obtained by perturbing inside that irreducible restricted parameter space, provided the separate core-dimension inequalities hold. A finite-gadget determinant proves a nonempty rank open on this restricted space; it does not assert that the special star/E products themselves have generic core rank.

## Dependencies and status

Actual radial and mixed-head equations are the proved formulas in the pinned `EXTENDED_CORE_BORDER_AND_SCHUR.md`. The elementary polynomial computations in Sections 1–3 are proved here for all `s>=6`. The passage from six detectors to arbitrary residual three-planes requires the separately proved Borel reduction. Exact finite gadgets must be independently checked; this note alone does not assert their existence.
