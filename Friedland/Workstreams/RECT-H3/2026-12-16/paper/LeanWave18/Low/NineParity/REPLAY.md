# First-axis-nine parity-aware propagation

Pinned baseline: 644d8c09da6d823ca7cdb823c8e56fe7baea3c4a of miracleyacchi-lab/open-math-research. Use Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474 plus verified Wave17 LateChecked Wave17NineFinal and its imports. Input source SHA256 is in INPUT_SHA256. Compile NineParityBand.lean with the paths of these dependencies in LEAN_PATH:

    lake env lean -M3850 -j1 -DwarningAsError=true -o NineParityBand.olean NineParityBand.lean

The hypotheses of FirstBand are only integer tests applied to strict short formats. In particular, all b≥9 with c=b+6 and all strict even b with b+4≤c≤b+7 are now unconditionally discharged; there is no parity condition in the first conclusion. Propagation uses the checked actual matching/grid witnesses at exactly the earlier widths that occur, with no extrapolation of rank by numerical testing. The finite reflector tests only which previous seed widths can occur in a width/gap/parity class. This result does not dispose of the remaining short list.
