# Item 4: one fixed third placement, simultaneous middle ranks

Base: `780c19c4a0e2fe128ad5687e2b5450168259ea5d`. Only `smallWide`; no item 13 changes.

* `common_middle_of_fixed_seats` and `literal_receiver_of_separate_middle_witnesses`: once physical third factors and every row's seat are fixed, different middle witnesses can be combined via the product of nonzero minor polynomials in the *same* middle variables. The resulting chart avoids any supplied nonzero gate. Its conclusions are not obtained by varying the third placement from one seat to the next.
* `unit_seat_local`, `unit30_local`, `unit30_common_middle`: thirty unit-only seats for receiver 0 of (15,66,118; R=593) span at a single middle point. Each compiled list verifies disjointness from the head, length and no duplicate middle mark. The witness is a literal polynomial quotient, not an arbitrary matrix. Lists are generated from the fixed exact receipt.
* `one_donor_projected_axes` and `place_successor_units`: the single-donor analytic mechanism and the successor-head row permutation are proved. The latter preserves the successor annihilator while prescribed ordinary successor marks project to prescribed free receiver axes.
* Exact C audit of the pinned receipt: 401 unit-only seats and 183 seats with one nested ticket each; no multiple nested tickets at any seat of this first format. Of the 183, 53 use ordinary successor-head marks. The exact audit also checks counts, mask support, and the preceding label prefix. These counts are not themselves proofs of rank in Lean.

The full receiver and item 4 remain open. The next step is to discharge the remaining nested seat premises using the fixed-frame and successor-permutation proofs, not broad numerical inverse rechecking.

## Exact fixed third placement

The 8,895 third assignments are recorded as 570 numeric blocks. The C replay compares all assignments to the original pinned receipt and the old ASCII digest. The Lean decoder and full cyclic third placement are verified, and the exact seat-9 occupancy iff is proved. The previously closed actual nested seat is now proved with this very full receiver-0 placement, not with a different local third tuple.

Replay the structural audit and unit source generation against the bundled exact input with `python3 Replay/audit_seats.py Replay/PairedFirstExact153.json` and `python3 Replay/gen_unit0.py Replay/PairedFirstExact153.json /tmp/SplitPilotUnit0_162.lean`. The checked source and the regenerated source agree. See the adjacent logs for strict compilation and independent kernel replay. Normal Lean builds use the predecessor packet's pinned toolchain and permitted imports.

An exact C audit checks the ordered middle/third labels for every one of the 810 unit rows. For 395 pure rows the third label is that of the eval ticket, not the middle label. The audit is included to prevent substituting the wrong raw factor. Those 810 row identifications are not yet individually kernel theorems.

The terminal `pilot31_common_middle` verifies common middle full rank for 31 of receiver 0's 39 seats: the thirty literal unit matrices and the nested seat 9 polynomial. It uses one common tuple, off every prescribed nonzero gate. The remaining eight local rank inputs, literal origin integration, other receivers, and GridSpan are not claimed in this packet.

[Receiver 0 nested-seat families and common middle rank](../PaperProofFromH3-Row4Receiver0Rank/README.md).
