# G29 first left residual: state versus observation

Final accepted 552 sources:
- G29Temporal01LActual552Joined.lean:51 first_five_hundred_fifty_two_actual_joined gives endpoint vector = (exactScaled^552).mulVec actualInitial and every observation 0≤k<552; its type gives no interior state vectors.
- G29Small01LeftPolyPrefix552.lean:15 packed_prefix552_physical gives equality of the archived Padé moment digits and physical moments for k<552. It is scalar, not a vector state result.
- G29Temporal01LActual32At520Core.lean:49 next_thirty_two_actual_of_row_match takes exact row-mass identity and gives endpoint plus moments. The joined theorem uses accepted expected_word_actual_mass, literal equality of rowTape with original physical rowTape, and same physical boundary and observer, not just hashes.
- src/G29KrylovTemporalBatch.lean:15 temporal_batch_of_tapes constructs all sparse physical recurrence steps on every tape digit. The state induction exists inside temporal_moments_from_steps, but neither theorem exports all states. The new all-state result uses the same deterministic row equality; no existing receipt is counted as full state readback.

New G29TemporalStates1248.lean exports ∀ k ≤ m, (fun j => (digit (2^32) (W j) k : ZMod 1009)) = ((A.map (Nat.castRingHom (ZMod 1009)))^(start+k)).mulVec v. It uses identical temporal_steps_of_sparse_exact; no observer, endpoint carry assumption, or new arithmetic certificate. The digit bound and sparse exact coefficient bound are maintained before readback.

The 552→584 pilot consumes the same row results, then measures one coordinate. Q from packedQ base 2^40 is remapped over times 552..583 to reverse coefficient positions 31..0; the original state of coordinate 0 is one base-2^32 word. The integer product coefficient at 31 is 7,376,699 (external exact computation and hashes in PILOT-INPUT). 32·1023² < 2³², and also 1042·1023² < 2³² for a full prefix. The exact vector identity still needs all earlier state consumers, one weighted sum per coordinate, and cancellation mod 1009. No determinant claimed. Does not retry earlier observer optimization.

For the full route without rechecking previous source rows: the 8→40 family begins at left32/G29Temporal01LActual32At8Core.lean; at 40,72,104,...,520 the matching exact-row Core and joined source modules are already present. Reuse the same accepted row modules by imports, instantiate only new proof consumer, pack one short exact coordinate readback (or join tapes at 2^(32·window offset)), then compare the actual weighted output against the original Q orientation. The distinct 0→8 receipt must be examined before generalizing, and future 1040→1041 termination must include v_1041 even though required moments stop at μ_1040. Carry-bound inequality is uniform; coefficient readback and same physical v_0 are non-negotiable. Do not make 1041 per-coordinate modules: sum over windows and shard certificates with the same source constraints, after the pilot measures true weighted end-to-end cost.

## Accepted pilot measurements
Lean 4.33.1, strict -j1 -M3350 -DwarningAsError=true, independent leanchecker -v; receipts in Pilot/log with per-source+object+log SHA-256. Only standard three or a subset.
- Generic state export 2.788 / 3.607 s strict/K; 2,380,688 / 2,059,436 KiB; guard wait 62.368, hold 6.486 s.
- Conditional local 33-state row consumer 3.053 / 4.218 s; 3,154,364 / 2,725,896 KiB; wait 1.088, hold 7.345 s.
- Actual 33-state proof for the same 552→584 original matrix, coordinates and initial vector 2.883 / 4.599 s; 3,163,924 / 2,745,536 KiB; wait .002, hold 7.571 s.
- Literal coordinate-0 arithmetic 2.108 / 3.659 s; 2,377,756 / 2,059,492 KiB; wait 6.160, hold 5.842 s.
- Final physically weighted coordinate-0 consumer 2.901 / 5.035 s; 3,167,160 / 2,746,104 KiB; wait .002, hold 8.018 s.
Accepted measurement total 34.851 s strict/K, finite failed fixups separately saved; excludes waiting and all legacy primary window work. This shows no duplication of temporal Data/moment computation is needed for same-window weight consumption. It does not turn a one-coordinate timing into the full 1041-coordinate cost. Next decision criterion is bulk literal certificate validation (same type, subrange up to ~32 coordinates or one combined manifest), and cumulative wrapper costs for historical state families. Exact full vector witness and first determinant remain mathematically unsupplied in Lean.

### Original trajectory
552→584 sealed 22/22, 124.501 / 90.548 s strict/K, 213.529 s shared acquisition wait, 216.766 s hold. Start NEXT window 584→616 after full seal with exactly one old-route runner and one module per guarded lease; generated only was saved separately. Use its latest sealed receipts as the only advancement, not live generated files.
