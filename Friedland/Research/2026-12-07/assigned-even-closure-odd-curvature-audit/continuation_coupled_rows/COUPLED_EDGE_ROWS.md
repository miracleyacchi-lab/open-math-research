# Exact rank criterion for independently selected coupled edge rows

2026-12-07. This complements the odd three-dimensional-component calculation. It is a linear-algebra theorem with explicit independence hypotheses, not an assertion that the existing pure-strip equations already satisfy them.

## General coefficient-subspace theorem

Let `A` have dimension `a`, let `D` have dimension `U`, and fix a core row space `K subset A tensor D`. For each group `e` fix a coefficient subspace `L_e subset A`. In group `e`, choose `c_e` rows independently from the family

`{ alpha tensor v : alpha in L_e, v in S }`,

where `S` is an irreducible algebraic family spanning `D`. Each row has its own independent factor parameters. Rank-one product classes in a matrix quotient are an allowed choice for `S`.

For a set of groups `F`, put `L_F=sum_(e in F) L_e`, and let `pi_F` be the quotient map

`A tensor D -> (A/L_F) tensor D`.

Then the exact generic remaining dimension is

`delta = max_(F subset groups) ((a-dim L_F) U - dim pi_F(K) - sum_(e notin F)c_e)`.   (1)

The empty set is allowed. The expression is automatically nonnegative for some `F` if any quotient direction remains; if the allowed spaces span the whole ambient, the full set gives zero.

Proof: pass to `Q=(A tensor D)/K`. The row family in group `e` spans the image `E_e` of `L_e tensor D`. Independent generic representatives from spanning irreducible families have rank

`min_F (sum_(e notin F)c_e + dim sum_(e in F)E_e)`.

This is the vector-space Hall selection theorem proved in the previous `literature_core/SHARED_CORE_RANK.md`, Section 2. Its extension from arbitrary vectors to spanning families uses determinant multilinearity separately in every selected row. Also

`dim Q - dim sum_(e in F)E_e = dim ((A tensor D)/(K+L_F tensor D))`

`= (a-dim L_F)U - dim pi_F(K)`.

Subtract the selected rank from `dim Q` to obtain (1). No assumption about the relative positions of the fixed core subspaces is used.

## Fixed graph-edge coefficients

For a graph on `a` vertices, take one line

`L_e = span(e_i-e_j)`

for each edge `{i,j}`. A row has the coupled form `(e_i-e_j) tensor v`; it evaluates the difference between the two coordinate components at the SAME product `v`. This correlation is retained in (1).

If `F` has `kappa(F)` connected components, including isolated vertices, then `dim L_F=a-kappa(F)`. The quotient `A/L_F` identifies all vertices of each connected component. Formula (1) becomes

`delta = max_F (kappa(F)U - dim pi_F(K) - sum_(e notin F)c_e)`.   (2)

Thus graph connectivity alone is insufficient: every component quotient of the actual core space appears in the criterion. With no core rows, the common first-coordinate mode alone gives at least `U` dimensions of corank on a connected graph. In the quotient by that unavoidable common mode, (2) is the exact rank criterion for the independently selected edge-product rows.

For fixed nonzero coefficients `(e_i-gamma_e e_j)`, use the actual rank of their coefficient lines `L_F` in (1). There is no license to replace it by the unweighted incidence rank when the cycle products of the `gamma_e` are not one. This keeps the coefficient correlations, including possible cycle cancellation, in the theorem.

## A minimal genuine cancellation example

Take `a=3`, `D=F`, and the three cyclic edge rows

`(1,-1,0)`, `(0,1,-1)`, `(-1,0,1)`.

Their nonzero-entry support has a matching of size three, while the matrix has rank two because the three rows sum to zero. In (2), taking the connected full edge set gives corank at least one, and the other subsets give no larger value. The formula therefore captures the exact cancellation that support matching misses. Tensoring with `D` leaves a common-coordinate corank of `U` even if every edge receives `U` independent products.

The earlier `3 tensor (2q+1) tensor (2q+1)` shared-core example is a stronger geometric cancellation obstruction. This simple graph example isolates the same logical issue: a support graph does not encode algebraic dependencies of the actual row coefficients.

## What this theorem does not permit

If several rows are constrained to use the same independently chosen product, one cannot simply treat them as independent slots in (1). A determinant can then have degree greater than one in that shared product, and the separate-row multilinearity argument no longer proves attainability from a spanning family. Likewise, coefficient vectors and product factors that are coupled through a common strip solve cannot be declared independent without an actual parameter witness.

The odd baseline proof avoids this gap for its three-row blocks by a direct identity: the rows are exactly a basis of `A_0` tensored with one freely chosen rank-one product. Such full common-evaluation blocks reduce the matrix core by the span of their products. Its proof explicitly produces the common product from the actual nonlinear tails and external interpolation data. It does not invoke (1) for three falsely independent scalar choices.

For a future actual strip reduction, (1) is applicable only after identifying independent product parameters for its individual graph rows, or after proving a nonzero joint minor on the correlated parameter space. It provides a precise target and obstruction test once that transfer is available; the transfer itself remains separate.
