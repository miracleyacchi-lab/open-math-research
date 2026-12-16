# Mixed rational heights with a fixed shadow budget

In RectangularH3.Middle34, Allowed.fits realizes every allowed cell
of width 1,2,3,4, including the genuine matrix defect at width one.
lots_grid combines an arbitrary list (q,p,n) of allowed cells of width q,
owner count p and multiplicity n. It requires only sum(q n)=c and
sum(p n)≤R. All charts account for exactly the same global budget R.
Unused marks are upgraded from arms by Piece.close. No optimality of
the fixed-size search Mosaic is required: every accepted ticket is an
instance of the proved construction. The critical sample (13,13,111)
uses 27 quarter cells with five owners each and one ternary cell with
four owners. (13,16,97) uses one extra label via the true completion.
The shared global Fits construction and the actual extension to the
target b are bundled in this module. Requires WidePencilLift35,
WideMatrixTail30, SplitGridBridge26 and WideThird35. Does not exhaust
the complement.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early34Mosaic.olean Early34Mosaic.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
