# Mixed ribbon cells with arbitrary orientations and outside labels

Middle37.Cells.New.fits accepts a low- or high-rate core only after
checking its actual width, height progression and cost. Unlike a
single rational-rate construction, no q|c, p|R or common-density
hypothesis is imposed on a cell. The same outside rank R is used by
all cells. The pure tail in excess receives the existing transverse
arms; a high seed narrower than q is first padded by an actual pure
q-strip. Transposition swaps the two outside axes. assembly attaches
two arbitrary lots with qn+um=c and pn+vm≤R and returns GridSpan.
No integer volume argument replaces the geometric test. Depends on
Early35Ribbon, WideBalanceFinal36 and WideHighRates36.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early37RibbonCell.olean Early37RibbonCell.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
