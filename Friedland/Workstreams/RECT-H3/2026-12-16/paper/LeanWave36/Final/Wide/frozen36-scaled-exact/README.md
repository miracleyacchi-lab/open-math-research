# The scaled join is strictly stronger than the old window test

Dependencies: WideScaledTwoThree36, WideCriticalRates36 and WideExactRates36.
For all r,k≥1 put a=6r+2, q=4r+1, p=(3r+1)(2r+1),
b=(2r+1)(3+qk), c=q(3+(6r+1)k), R=p(3+(6r+1)k).
Scaled23.off_window_family proves Strict, c>L, exact critical rank,
failure of rateWindow at the actual reduced rate, and GridSpan at R.
In particular Scaled23.primitive proves the denominator really is q
and the excess is r(6r+1). No appeal to a search or to an unscaled
chart of the same density is made. Failure of rateWindow is not
failure of every previously proved gate.
