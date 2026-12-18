# Item 4: audited receipt adapters toward batch NEAR12 proof

**Scope: C for integer checks, O for unverified Lean adapters.**
This packet proves no new GridSpan theorem. Not part of submission until
imports and all proof obligations below are checked. No work on item 13.

## Replay (no finite-field rank matrices)

    python3 audit.py /path/to/open-math-research > /tmp/catalog-replay.jsonl
    cmp catalog.jsonl /tmp/catalog-replay.jsonl
    sha256sum -c SHA256SUMS

The exact inputs are `near12.py` and `near12.log` read with
`git show` from `1660eff1a996e3ec08a68beabc19a621409667b0`,
under `Friedland/Workstreams/RECT-H3/2026-12-16/twelve-sixtyfive-and-seam-atlas/`.
The local copies `paired_roster_catalog155.py`, `audit_banks.py`
and `batch_inputs.py` preserve the existing arithmetic extractors.
`audit.py` extracts only the existing `make` operation from
`audit_banks.py`, then checks ordinary/core/tail/terminal origins,
receiver head and complement sizes, one masked-ticket surviving-index
range and its paint, frozen bank data and ordered column counts,
exterior third labels and slot consistency, and the critical rank.
It does not apply a conjectural arithmetic result to continuous marks.

Of 102 formats with 125,874 seats, the audited single-ticket bank and
pure-origin predicates cover 97. This comprises 93 ordinary/core/tail
formats, and four with terminal-band products:
`(15,66,118;593)` (already separately closed),
`(16,78,139;751)`, `(16,81,145;783)`, `(18,103,187;1133)`.
No single-ticket bank failed the audited shape conditions.
The remaining five formats have 28 multi-ticket seats:
`(17,71,128;722)`, `(19,72,128;807)`, `(19,75,136;850)`,
`(22,88,157;1147)`, and `(22,91,163;1191)`.
This classification covers the **pinned paired residual catalog**, not
all of `finiteNear` or the fourth item.

## Route to a data-only catalog (no rank matrix replay for these 97)

1. Generate audited lists of owner masses, interval starts, core/tail
   widths, paint masks, and per-seat ordered third labels, ordinary
   middle labels or bank specs. Generate only the data, not repeated
   scripts with shape literals. Check intervals/sums/paint/slot/bank
   order in Lean using decidable certification split by receiver.
2. Obtain interval `roster` from `intervalRoster`, and next from
   `finRotate`, preserving the same marks for all receivers. Use
   `ThirdReceipt` / `ThirdReceipt.mark_fits` /
   `ThirdReceipt.mark_exterior` for cyclic third slot checks.
   `ThirdReceipt.specialize` is already shape independent.
3. Instantiate `BankOK`, `bankEquiv`, `bankMatrix`,
   `bank_matrix_local` and `bank_column_readback` for the actual
   `b, M`, and use `UnitListOK` / `listedUnitBlock` / `unitPoly_local`
   for the pure-only seats. The local algebraic rank theorem takes
   **any** donor frame and needs disjoint receiver/successor free
   sets; `catalogFrames_disjoint` drafts the shared middle-frame
   choice for arbitrary dimensions. Use `catalogTailFrame` for the
   donor frame: the stock sum-frame of the pilot assumes the first
   tail coordinate equals the first free coordinate; that coincidence
   cannot be built into the catalog. Use matched frames in both rank
   and actual-origin lemmas, never reorder only one side.
4. Generalize the zip checker `raw_recognized188` and receipt
   permutation/readback of `close.template`. They currently mention
   `16,71,131,689`, and the owner formula `min (e/43) 15` is local
   to that format. Replace it by a checked owner label in each receipt
   (or a once-verified interval lookup); no need to reduce roster inverse
   on every column. The trailing branch uses the right-hand variant
   of `CoreBand.hband`, base `W+T` and full terminal width
   `M-(W+T)`, with `unit_recognize_core`; this same concept is
   already proved, not a new geometric rank assertion. Paired color
   offset comes from the receipt, not the pilot's hardcoded `2`.
5. Project pure/combination rows with the same chart by extracting
   `middleRows_g_project` into one decoder theorem for the sum of
   a pure-seat type and a bank-seat type. For masked columns apply the
   drafted `catalog_combo_origin` to exact donor/successor labels,
   the same successor quotient in the shared middle frame, the
   literal cutoff and given surviving slot. Apply `paired_certificate_of_tagged_middle`
   and `grid_of_paired_receipt_certificates` unchanged.
6. First specialize the generic decoder to a new format, preferably
   `(17,76,147;798)` as no terminal or multi-ticket path is needed.
   Test the boundary `(16,78,139;751)` separately, then dispatch to
   the checked catalog using exact rank `expected`.
   Keep double-ticket seats on their separate archive-bound path.

The audited Python count is not a Lean theorem furnishing
`BankOK`, the raw/readback equalities, or the finite catalog coverage.
At this checkpoint the new shape-independent Lean source is a draft;
the common data-only middle and raw decoder and the catalog dispatch
are still unimplemented.
