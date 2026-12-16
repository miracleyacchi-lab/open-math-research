# Early atlas to strict H3

RectangularH3.Middle29.Early.grid_except proves the required GridSpan
without assumptions about any unprocessed keys for 13 ≤ a ≤ 24,
a ≤ b ≤ 64, b < c ≤ L+4, Strict a b c, outside the 59 literal (a,b,c)
entries of Early30Core.outstanding. The 59 are distinct, valid keys.
The full early wing has 11,296 formats; 11,237 are covered at this gate.
early_iff_list gives the converse too, and official_iff_list splits H3
into these 59 actual witnesses, the separate upper deficit endpoints
within the wing, and all strict formats outside the wing.

The previous endpoint reduction, early21plus (including Early30Point)
and early24delta (including Early30Registry) are required. Use the later
winggate31 with the two independently verified a=13 certificates to
shrink the 59; no GF(5) numerical result supplies a proof here.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early30Official.olean Early30Official.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
