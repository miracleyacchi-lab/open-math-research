# FORTYEIGHT: exact-rational correction and replay

**C, not a rank proof.** The pinned paper program was not strictly rational in Python. Recomputing in rational arithmetic preserves every terminal exit label in the three tested row sets, and the direct witness covers the same full intervals without a gap. Intermediate values are not all identical. This packet supersedes the numerical-exactness assertion for the original FORTYEIGHT comparison, plain-cover63 and slim-cover64; it does not edit them.

## Cause and certificate

In the original blocks() at line 73, k is an integer from floor, and the denominator may be the integer 2 returned by min/max. Then k/2 is a Python float. The half-integer itself is representable on this input, but its products with fractions and subsequent divisions can round. The one-line rational.diff promotes k to Fraction first. The pinned file is left unchanged.

For the certificate, exact.py instead rewrites **all 142 ordinary division sites** in the hash-checked source to Fraction(n,d), checks operand types (int or Fraction) at runtime, rejects float literals and augmented division, and checks no ordinary division remains in the syntax tree. The integer floor divisions, integer square roots, rational bounds and bisection steps have not been relaxed. There is no floating-point error tolerance in the certificate.

## What the logs certify

* **replay.log**: 395 construction endpoint groups and the direct 741-row witness. It checks the tag of each row afresh (301 mixed, 250 submersion, 180 wide, 10 empty), then the continuous cover on 527 discrete axis/layer pairs over 3,736 closed aspect subintervals. See PROOF.md for strict ratio endpoints. No prior subdivision or tag comparison with floating point is needed.
* **compare.log**: exact replay of the original 1,439 leaves, expanded into 7,384 terminal inputs, and of the 500 replacements producing 1,950 terminal inputs. This also checks the old compression without assuming the paper execution was exact.
* **audit.log**: diagnostic three-way comparison on these fixed terminal inputs, not a second proof method. It checks the old program, the full rational evaluation and the one-line patch; it imports compare.py, so its middle section repeats compare.log. The counts below are per row set, not cumulative or disjoint.

| Row set | Rows | Old float origin | Different M | Explicit comparison results | Changed explicit traces | Changed exit tags |
|---|---:|---:|---:|---:|---:|---:|
| Expanded | 7,384 | 3,364 | 35 | 729,162 | 0 | 0 |
| First compression | 1,950 | 1,314 | 35 | 416,331 | 0 | 0 |
| Direct | 741 | 520 | 33 | 173,449 | 0 | 0 |

A float origin is a row with at least one ordinary division of non-float arguments producing float; only line 73 was observed. The beta count in audit.log is for the first orientation saved as beta, not both block orientations. A name with suffix _different counts the selected float-valued local in the snapshot at return of box() whose **exact binary value**, converted to Fraction, differs from the strict rational result. M is one such local. mixed_final and submersion_final count rows on the corresponding exit where at least one selected local is a float (mixed or mixedL: cost, T, right, rho; submersion: M, h, rho0, D1). These are not counts of changed exit decisions.

The comparison trace contains (line, column, result) for each explicit ast.Compare expression executed by box() and its callees, preserving short-circuit evaluation. A chained comparison contributes one result. It does not include implicit comparisons inside min, max or library routines, individual comparison operands, or branch decisions made while searching for the cover. The absolute-error line concerns only the named snapshots and is diagnostic, never used to accept a row. The optional patch is checked against the strict evaluation, with the three-character column offset on line 73 normalized.

## Limits

M: endpoint and interval implications only, in PROOF.md. C: numerical replay above. O: geometric soundness of the exits and the complete Lean proof of largeFirst. The separate pure natural-number routing and width lemmas in box-cover65 and box-width66 do not call the historical Python program; no Lean or kernel run is asserted by this packet.
