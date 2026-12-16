# Unbounded first axis, all critical third-axis denominators through four

WideRampFinal35.unbounded_through_four (namespace RectangularH3.Wide29)
proves GridSpan a b c (expected a b c) for Strict a b c, a≥13,
c∣3R or c∣4R. No upper bound on p,a,b,c, no extra aspect threshold,
no denominator-dependent lower bound on b, and no geometric input.
The rate gate remains and is not equivalent to general H3.

Dependencies: WideRampRoom35 imports WideBackFinal30. WideRampLift35
imports WideRamp35, WideRampData35 and WideHeight34. WideRampFinal35
imports those terminal modules with WideRampRows35 and WideThird35.

For a large numerator p=qR/c choose r=25+(p−25)%9 at q=3, or
r=31+(p−31)%16 at q=4. The frequency-appropriate seed has height i
congruent to a modulo q, qi≤2r+q², and width w with qw+3≤3r.
Apply Ramp.grow for k=(p−r)/q². Since 2p<qa, the height i+2qk is at
most a and has the same residue. The ceiling estimate 3p≤qb+3
pays w+3qk. The remaining height is added by the exact pure-arm
construction. At the resulting width the actual marked block is
assembled and projected before the original axes are restored.
The smaller numerators are covered by the height charts; the
nonreduced cases by half_third or integral_third.
