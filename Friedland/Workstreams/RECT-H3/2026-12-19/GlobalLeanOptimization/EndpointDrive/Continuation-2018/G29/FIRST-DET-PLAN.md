# 010 terminal consumer and final 26-lane boundary (typed source audit)

The already accepted RectangularH3.Krylov.Small01LeftPolyTapes.exact_left_det_ne_zero_of_tail_0941 consumes

    (tail : ∀ i : ℕ, 296 ≤ i → i < 2082 →
      (digit (2^40) packedmoments i : ZMod 1009) =
        moments exactScaled actualObserver actualInitial i)

and concludes RectangularH3.External.G29.Small01.Bank0.exactScaled.det ≠ 0. It internally uses frozen packed_prefix296_physical for the earlier indices. G29Small01ExactLeftDet0941.lean and its actual source/strict/kernel receipts are in h3-publish-0941/Verified/G29/ExactLeftDet/; no rechecking necessary.

Final implementation skeleton, **non-runnable until a future accepted G29C2082Prefix exists**. This sketch is not a new accepted theorem:

    import G29Small01ExactLeftDet0941
    import G29C2082Prefix

    namespace RectangularH3.Krylov.Small01LeftPolyTapes
    open RectangularH3.External.G29.Small01.Bank0
    theorem exact_left_det_ne_zero_2082 : exactScaled.det ≠ 0 :=
      exact_left_det_ne_zero_of_tail_0941
        (fun i _ hi => packed_prefix2082_physical i hi)
    #print axioms exact_left_det_ne_zero_2082
    end RectangularH3.Krylov.Small01LeftPolyTapes

Avoid re-expanding Padé versus Bézout; the existing theorem already supplies normalization and degree hypotheses. When terminal prefix arrives, consume both inputs in one real Lean and independent-kernel verification (import closure unmeasured). An interim prefix cannot discharge every i<2082. Don't add a conditional wrapper with no new claim.

Last standard-width endpoint is 2056; final step is exactly Δ26 (indices 2056–2081) and the resulting state is A^2082 v. Run stream_batches.py:replay from pinned 2056 with batch26 and compare the corresponding 26 digits, not 32 including outside the original tape. In the current checked scheme use existing chunk strides (1056-bit state slot, 1024-bit carry slot) unchanged: new state words have 27 active base-2^32 digits, carry words 26, so each fits its slot. Set ell=26, masks to sum (1023 << (32*j)) for j=0..26 and sum ((2^22−1) << (32*j)) for j=0..25, and derive X=getState % (B^26) and final state extraction at digit26. Same temporal_batch_of_tapes consumes fresh 26-lane rows and observer with m:=26. Only typed Core/Actual/Prefix lengths change (Fin 27 for state bound, Fin 26 for carry/observer and new Padé comparisons); existing chunk-location and row-support lemmas can be reused. Do not run final window until its actual predecessor and exact Padé pins are accepted. No expected equality beyond 2081.

That is one of eight determinant fields. Matched left/right physical determinants, shared hole correction, support, combined roster integration, unconditional GridSpan and official cut are separate. V15 fixed q152 Fourier uses disconnected residue blocks on a different integer matrix and different physical orbit roster; arithmetic fit and explicit physical bridge do not help instantiate this tail.
