# Low first axes and certified short strips

WideLowData35 imports WideRecord29. WideLowRows35 checks 54 ternary
and 54 quarter entries covering every 4≤a≤12 and q<p<qa/2, p coprime
to q=3,4. Each supplies a height-liftable exact core and a proof about
every shorter b in [a,w). For those strips the literal ceiling and
strict upper bound are evaluated by the Lean kernel. No numerical
rank computation or endpoint extrapolation is used.

WideLowFinish35 imports the rows and WideHalfThird35. The shorter
targets are either covered by b∣R (integral_middle), or are exactly
(4,4,8), (5,6,16), (6,7,8), (7,14,60). The first three have direct
split trees. The last uses a (7,4,4;5;0,12,0) owner chart plus a
(7,4,10;0;0,58,5) pure-arm rectangle and fifteen copies of the resulting
block. low_grid joins each certified row to the general height lift
and returns actual GridSpan. The complete rate theorem is separate.
