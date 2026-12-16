# Actual GridSpan at arbitrarily large reduced denominators

Use the validated upstream Wide29 modules, including Wave36's WideResidue36, WideExcess36, Early35Unit, WideRibbon36, WideTiling36 (see the explicit imports). The new build order is WideSingle36, WideHinge36, WideGeneral36. Build and axiom logs are adjacent. No numerical certificate or guessed genericity is assumed.

For Strict a b c, R = expected a b c, s≥1, s+2≤min(a,q), s²≤q, q|c, qR=(q+s)c, and (2+(a−4)%q)(q−1)≤b, ribbon_critical proves actual GridSpan a b c R. Coprimality gcd(q,s)=1 can replace explicit divisibility. For s=1 it suffices to have q≥3, b≥q²−1, qR=(q+1)c. The construction uses marked strips, a proved sparse pure-arm geometry, exact additive costs and a height lift; it is not a conditional rank oracle.

This is not a proof of all H3. A general R/c, too narrow b, or other missing hypotheses are not covered by this theorem alone.
