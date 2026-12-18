# Rectangular H3, item 4: paired receiver 3

Scope: the paired NEAR12 format (a,b,c;R) = (15,66,118;593).
The receipt is the exact ordered source
`PaperProofFromH3-Row4CommonSeats/Replay/PairedFirstExact153.json`
(SHA256 ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f).
This packet does not alter item 13 or any other PaperInputs row.

The architecture reuses the full chart, physical origin, frozen bank
and coordinate-seat lemmas. It checks only finite index/descriptor data,
not ranks of one thousand separately specialized numerical matrices.
`SplitReceiverJoint174` constructs a joint polynomial matrix and proves
the common column identity and coordinate-seat rank argument uniformly
in the receiver of this format. `SplitReceiverReady174` connects arbitrary
off-guard, full-rank joint evaluations to an actual ReceiverReady
provided the exact physical origin and middle projection hypotheses hold.

The third-axis proof assigns all 1,014 columns (39 seats, 26 columns
per seat) on one raw third tuple; it checks their exact correspondence
to the physical table. The origin theorem puts all 1,014 literal rows
(922 unit rows and 92 donor combinations) into one physical tangent
limit at the supplied middle and third tuples, under the displayed
chart conditions. The 26 unit-only middle seats have a common full-rank
raw middle point off any additional nonzero polynomial guard.

Files in Proof come with strict Lean and independent leanchecker logs.
Only the standard axioms are used. Set LEAN_PATH to the previous proof
dependencies and run Replay/check-local.py with the matching Lean
toolchain. SHA256SUMS records exact published sources and logs.

## Result and remaining scope

`receiver3_full_slice` proves the complete 66×118 = 7,788-dimensional
physical slice for receiver 3 on one actual configuration.
`receiver3_single_guard` exports it for later common-point assembly:
an off-guard full-rank evaluation of the same joint polynomial matrix
implies physical readiness without assuming coordinate third vectors
at that final evaluation.

Four of the fifteen receivers (0–3) are now individually closed for
this single format. The remaining receivers and one joint witness for
the whole format are still open. This is not a GridSpan proof for the
format, an item 4 closure, or an official rectangular H3 submission.

[Receiver 4 Lean sources and exact replay](../PaperProofFromH3-Row4Receiver4/README.md).
