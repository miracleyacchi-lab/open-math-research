# AOP split soundness and the (9,51,52) short-side witness

## Mathematical statements and scope

The augmented configuration space has genuine full rank-one tangent labels
and three kinds of auxiliary, single-arm labels. It is represented by
`SplitRaw26.matrix`, over exact scalar arithmetic. In a split of the
third coordinate, foreign owners contribute only a C-arm in the opposite
half, with the same A and B factors. Original C-only parameters are shared.
The two children do not get independently selected parent parameters:
`SplitShare26.realize_children` uses nonvanishing of a product of pulled-back
determinant tests on the single common parameter space. Each child's pullback is
nonzero by the injectivity of its parameter embedding.

`SplitCols26` gives mutually inverse actual row/column relabelings.
`SplitSupported26` checks all four block identities, including both
vanishing cross-blocks, and `MatrixBlock26` glues the two surjective
matrix maps. `SplitRelabel26` proves the two axis transpositions and
arbitrary finite type relabeling. `SplitFin26.route_sound` interprets
the stored checkable arithmetic split route, using the small certified
leaf and no unproved genericity lemma. This route theorem does not
assert that arithmetic routes exist for other dimensions.

`SplitGridBridge26` identifies the root with zero auxiliary labels with
the existing literal tangent map and exact integer-grid theorem. The
root dimension statement in `Nine51Closed26` is
`GridSpan 9 51 52 217`; it is not a theorem about all H3 parameters.
No modification of the official existential order or grid bound occurs.

## Build

Use pinned Lean 4.33.1 and the same Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
and prebuilt H3 imports as before. With those paths set in LEAN_PATH, build
one module at a time in `ORDER`. For example:

    export LEAN_PATH="$PWD:$LEAN_PATH"
    while read -r module; do
      lean -j1 -M3500 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit 1
    done < ORDER

`-M1850` suffices for the split index and supported entry-identity modules.
Control peak memory rather than combining all modules into a giant certificate.
The logs identify compiler/kernel acceptance of each bundled module.
They do not mean independent replay of the total ancestry or official
checker acceptance. No external checker, unproved axiom or numerical
rank oracle is used by any claimed Lean theorem.

The 182-node alternate route for (9,25,29;107), recorded in
`NineSplitRoute26`, uses the identical finite-leaf theorem and geometry.
Its alternate unconditional grid result is `grid_9_25_29_route` in
the same terminal module. The two existing exact arithmetic route
source hashes are listed as source inputs rather than duplicated here.
