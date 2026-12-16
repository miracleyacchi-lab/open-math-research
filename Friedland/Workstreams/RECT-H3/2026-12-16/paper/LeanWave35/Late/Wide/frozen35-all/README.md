# All strict dimensions, third-axis denominator at most four

WideAllThird35 imports WideLowFinish35 and WideRampFinal35.
RectangularH3.Wide29.denominator_le_four states exactly:
Strict a b c → 1≤q → q≤4 → c∣q*expected a b c →
GridSpan a b c (expected a b c).
Equivalently, every_through_four takes c∣3R or c∣4R. There are
no further constraints on a, b, c, deficit or slack.
The remaining gates c∤3R and c∤4R have NOT been discharged here.
This does not prove the unrestricted official theorem.

For a≤12 the checked low anchor rows and intrinsically shorter
strips supply the result. For a≥13 use the diagonal ramp and height
lift. Integral and denominator-two cases already have independent
analytic proofs. Each branch concludes the original bounded grid
with the same factors before every target tensor.
