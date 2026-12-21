# 17:59 D8 proposed row-pack: already implemented

The new proposal is the checked baseline B, not the declined previous
spaced central-digit / two-integer convolution pilot. No duplicate
performance experiment and no central 2×2 replay.

| Proposed object | Existing implementation |
| --- | --- |
| Original residue representative of R[k,j] | D8LargePanelData1624.rr (0..1008) |
| β, p, n, s | β=2^29, p=1009, n=392, s=8; all first-panel dimensions frozen |
| Packed B_k = Σ_j rep(R[k,j]) β^j | D8LargePanelData1624.ww = the packed Nat word for physical R row k |
| B_k's agreement with physical matrix | Packed row readback hw plus actual_D8_large_panel_readback1624 (donorReduced1522 L H pi eta) |
| T_i = Σ_k rep(U[i,k]) B_k | hpack left-hand side in zmod_matmul_of_exact_packed_rows1312 |
| T_i = D_i + p Q_i | hpack right-hand side, certified with decide +kernel |
| Global δ and nonnegative Q | e.g. row-block target (r) (k) := if 8 + r.val = k.val then 1 else 0 in D8LargePanel0R8To121703; local panel first global column=0; carry is the checked nonnegative quotient word |
| Left no-carry | hraw: ≤ 392 * 1008² < β |
| Right no-carry | hfit: target + 1009 * carry < β |
| Positional uniqueness and distribution | zmod_matmul_of_exact_packed_rows1312 consumes zmod_product_row_of_exact_pack (pack_ofFn_weighted_sum, exact digits), not direct inner products |
| Final physical consumption | simp_rw [actual_D8_large_panel_readback1624], then checked arithmetic theorem |

References: h3-publish-1312/Verified/D8Packed/PackedMatMul1312.lean;
h3-fivecore-poles/src/G29PackedProductRow.lean;
h3-publish-1624/D8Mixed/D8LargePanelData1624.lean;
h3-publish-1703/D8Mixed/D8LargePanelActual1624.lean;
h3-publish-1732/D8Mixed/D8LargePanel0R8To121703.lean.

The external code generates residues/words and quotient candidates, not
trusted kernel claims. The physical readback is reused; ordinary B batches
still check the fixed numeric word-packing identity hw in each module.
For a future new panel, naming that identity once at panel creation
would allow sharing it across batches without rechecking a sealed artifact.
Wider s would also be the same algorithm, requiring new exact physical
panels and digit checks, not separate mathematical evidence or a new
measured speed gain. Neither is performed in this continuation.
