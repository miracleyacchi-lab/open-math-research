# Exact integer-grid theorem for arbitrary reduced third-axis rates

WideRateArithmetic36 proves the integer owner plan and congruence selection.
WideAllRates36 uses WideDilation36 and WideSymmetricFinal36 (and the
already validated upstream modules). Adjacent logs report the Lean build,
axiom audit and separate kernel replays, including the two dilation modules.

Let Strict a b c and R = expected a b c. For ANY p,q with q>0,
gcd(q,p)=1 and qR=pc, arbitrary_rate proves GridSpan a b c R
provided a≥2qp+2. It includes the integral rate directly. For q≥2,
write p=q+s; all_rates only requires a≥2qs+2, b≥2q(q+s).
The progression lemma is sharper: e≥q, a=e·s+2+q·k and b≥e(q+s)
suffice given q|c and qR=(q+s)c, with no coprimality premise.

Construction: the Chinese remainder theorem chooses q≤e<2q.
For 1≤n≤q an explicit sparse pure slab of multiplicity s underlies a
width e·n ribbon with q−n owners. Take floor(s/(q−1))+1 strips of
n=1 and one strip of n=q−1−(s mod (q−1)). The count is exactly q+s,
the joined width W lies between q+s and e(q+s), and the inherited
arm counts are paid exactly. The lifted transposed anchor then
gives GridSpan at the actual critical rank. There is no rank-oracle,
generic-position, or experimental hypothesis.

This is not unconditional H3: e.g. a<2qs+2 or b<2q(q+s) can fall
outside this estimate. The hypothesis should be tested on the reduced
actual rate R/c, and other available chart gates can still apply.
