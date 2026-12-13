# Torus 13 x 258: kernel interface and one-base replay

2026-12-13 JST, SQUARE-H2 only. Exact official target:
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2`.

## Desktop and source provenance

Issue #2 report updated 2026-12-13T03:39:11+00:00, published 03:39:23 UTC;
pinned commit `de3dcf1e979e633056a305ab760c98ea646896cd`.
Counts: kernel_checked 1124, resource_deferred 200, blocked 42, running 1,
pending 1302; total 2669. Endpoint not verified; lock held; current
SquareH2.EvenSeeded8_15Part2PackedCheck11 (build) at report time.
Torus Cross and Local are resource_deferred, but this compact report omitted
both individual EXIT/diagnostic/fingerprint entries. No build_failed or
kernel_failed count reported. Four environment blobs match the report.

Research start `255cf3ce53367af24f15f15c58de8048a0f2c699`, nine commits ahead
of the desktop pin. Parallel direct-layout repairs changed the 12_34,
12_45, 12_46, 12_70 and nine a=14 anchor families, so do not reapply their
old diagnostics. At rebase check main `cf1613008a67b636c6d1c6026438413d7f76db7e`
was seven additional commits ahead, including the new Torus cross tiles and
local chunks (`torus-258-index-tiles/PROOF.md`). This new workstream preserves
those changes: the kernel-interface and indexed-input sources here are
**archived candidates**, not active replacements. No root import is added,
no existing source, CI, PC configuration or Issue #2 is edited. Do not
activate the indexed input while the new tiles are being checked merely to
repeat existing work. Its unchanged input source is still the following blob.

- TorusAnchor13_258Input.lean original blob `fdbf144a90590078d8a7dd6720d65b79a7ce1db3` (independently verified from exact base64 bytes).
- HeadCoreFactorPort `42926ac3e02e2f48c6942dec887d9f3f6e50b4cb`.
- HeadCorePackedCheck `03403650e37d177fa751144d40185204ae6f9ed2`.
- HeadCoreJointLift `614876abbed24e75109d52091ffbfefd1a4b89b0`.
- HeadCoreFiniteKernel `d3675b4c92ec365918e3c52305e49fda84329e84`.
- RectangularReplay1009 `0ae611b75a666184ae20dc0794e605f73a0e2823`.
- CompactElimination1009 `90fdbd4ee598cf7e4d479ea18ae0fa8ac9181d78`.

## New formal source candidates

`TorusAnchor13_258Input.lean` replaces the nested array construction by
Array.ofFn with inverse index (i/(13*29), (i/29)%13, i%29). The base factors,
marks, power implementation, exponent and modulus are unchanged. The new
pure_read theorem uses Array.getElem?_ofFn (confirmed at Lean v4.33.1) and
constant-divisor arithmetic; it is intended to prove each symbolic lookup
without expanding the entire 47502-entry array. This is a replacement
candidate only; do not add it as a second active copy of the same namespace.
All 47502 decoded indices and exact composite-modulus coefficients agree with
the old nested loops. This does not establish a Lean compilation pass.

`HeadCoreKernelInterface.lean` derives spans_of_kernels and bounded_of_kernels
from the actual complex local and cross kernel equations in the retained
HeadCoreFactorPort proof, not from completeness of a particular Boolean
checker. Its base_replay_kernel, base_residual and base_border use the
existing soundness lemmas; scaled_local_zero consumes ONE localOK on the
base matrix, the exact field-valued row/column scaling identity for each
original block, nonzero scales, and IsUnit of the ACTUAL selected scaled
residual-stack minor. It derives simultaneous local zero on the original
integer matrices modulo 1009; HeadCoreJointLift.complex_local_zero then
lifts that kernel condition. The generic scaling lemma also supports the
previous two-prime cross transport. No arithmetic result below is imported
as an axiom. The concrete power/entry scaling identities, selected minor
certificate and final two-prime bridge are still required in Lean.

## New exact checker replay

The independent audit now reproduces the actual distinction between
HeadCorePackedCheck.order (dynamic row swaps, trailing-column updates)
and RectangularReplay1009.replay (all row permutations made first, then
fixed pivot trace, all-column clearBelow). The matrices agree entrywise
modulo 1009; no equality of unreduced integer intermediates is asserted.
The base localOK predicates pass: 364 nonzero diagonal entries, 10556
zero residual-border entries. The selected scaled stack is 468 x 468;
its fixed-order CompactElimination1009-style replay passes upperOK with
468 nonzero diagonal entries and 109278 zero lower-triangular entries.
Its selection contains 92 original core rows and 376 scaled residual rows.
Base replay residue SHA256: d01b33991673b47d9c8b72fd5c37d78c441ddb776d34fdca887a339619a3de70.
Stack triangular residue SHA256: 0e45db9ed0e80ec9d3259ac03f14e0890fa1b5dcd3dbfd664ccd9b12a214c505.
The audit script optionally emits only row selections and digests, not dense
matrices. All NumPy operations are bounded modular integer arithmetic.

Reproduce: retrieve the original input at the pinned blob, then run
`python audit_index_and_replay.py ORIGINAL.lean --candidate TorusAnchor13_258Input.lean --certificate selection.json`.
This independently checks candidate blob `7bba839320505d5e0ec83cbb7e80d56a072fdd83`.
No actual Lean/kernel execution was available in this environment.

## Gates / status

Official parent reduction blob `9db47a73a371230a4a82175a6afa8d45ca6c8ddc`
read from official main; exact H2 retains 3<=a<=m, balanced-region
condition, three-slice odd-square exception, a != 5,6,7, ceiling rank,
Fin(2*a*m*m+1) factors and all shared-factor arms. PR #227367 read at start:
open, unmerged, mergeable=false, head ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f.
No push runs returned for the original start commit. No new CI initiated.
Git DNS failed; no local Lean toolchain or full checkout. No full preflight,
transitive fingerprint replay, full manuscript audit, compiler, kernel,
axiom audit, or official checker completed. This work is not an official
proof or a verified replacement. Stage 1 remains in force; next PC check
is the parallel active tiles, not the archived alternative. If the tiles
still exhaust resources, integrate this one-base structural method after
proving the concrete hypotheses, keeping the exact endpoint and standards.
