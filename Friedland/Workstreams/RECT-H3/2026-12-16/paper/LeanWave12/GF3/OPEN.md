# Remaining Lean work (not algebraic unknowns for the two recorded seeds)

Both fixed seeds have explicit external exact GF(3) witnesses; no new search is needed. This capsule does **not** prove either complete concrete GridSpan in Lean.

1. Build per-label packed matrices checking Q times **the literal normalized AX and BY arms**. Do not infer this product from independent dimensions. The two-bit-plane arithmetic checker handles arbitrary inner dimensions without carry bounds; the scalar/wide reference checker and a typed 396×396 inverse are verified.
2. On each owner, check (H_k G_k=0), (H_k S_k=I), and the normalized ([G_k|S_k]) product. Use `GF3Wide.selectedColumns_right_inverse` to extend a normalized-column right inverse to the actual ambient columns, or use the same coefficient extension in an explicitly normalized variant of `GF3WideTangent`.
3. Check within each donor group (10 groups of size 396, or 24 groups of size 525) that the actual local matrix entries are (Z_{tk}(H_k G_t)_{ij}); verify local inverses using `Packed3Fast.mul_of_rows`. Then `GF3Wide.donor_grouped_surjective` uses actual zero weights off the groups, avoiding a global dense inverse. No dimension count or experiment substitutes for these identities.
4. Assemble fixed `Valid` (prefer field wrappers and block-specific Data modules), apply `GF3Wide.grid_of_factored3`, and audit exact theorem against `expected` and kernel axioms. Only then can the concrete leaves be discharged in the short-axis proof.

The current checked logarithms distinguish mathematical transport (M), independent numerical replay (C), and omitted formal integrations (O). The raw recorded 396-square inverse uses the physically stored matrices, not the unverified link to normalized genuine donors; its theorem should not be described as a concrete GridSpan result.
