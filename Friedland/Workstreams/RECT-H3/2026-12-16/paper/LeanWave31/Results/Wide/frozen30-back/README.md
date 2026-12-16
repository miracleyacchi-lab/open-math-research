# Exact reverse densities at unrestricted third axis

After the Wave 29 wide core and bands (WideFinal29), build WideBack2S30A0,
WideBack3S30A0, WideBackRoster30, WideBackFinal30 in that order with
Lean 4.33.1 and -j1 -DwarningAsError=true. The certificate sources
contain all Route derivations; no numerical validation is used as proof.

The Lean theorem RectangularH3.Wide29.wide_third_denominator proves
SpanAt a b c for Strict a b c, 13≤a≤24, b≥65 and (c ∣ 2R or c ∣ 3R).
There is no condition on E, excess, or the location of c relative to L.
The terminal compilation audit lists only standard axioms. Kernel replay
logs are separate, with only actual runs recorded.

The analytic bounds c<R and 2R<ac make every nonintegral third-axis
density with denominator 2 or 3 fall in the checked low-rate catalog.
Theorems backTwos and backThrees cover 102 and 198 rates respectively
(408+1188=1596 seed obligations, including two consecutive multipliers
and all residues). For q=3, p=4,5 the start width 300 follows from
3ab≤5(a+b+c−2), not an extra input. The integral case uses the matching
theorem. The reoriented construction does not assume Strict a c b.
The other density cases remain open unless covered independently.
