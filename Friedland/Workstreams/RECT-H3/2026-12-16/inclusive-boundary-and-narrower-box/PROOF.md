# Inclusive upper boundary, high-ratio closure and a smaller finite box

Work over \(\mathbb C\). For \(4\le a\le b<c\le(a-1)(b-1)\), let \(L=a+b-2,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R\). The affine rank-one cone has dimension \(L+c\), so parameter counting always gives \(\operatorname{grank}\ge R\). Each assertion below proves the opposite inequality in its stated domain by the literal tangent map.

1. **M, inclusive upper boundary.** For \(c=(a-1)(b-1)\), \(R=c+1\); this works for *every* allowed \(a,b\). The [actual tangent proof](INCLUSIVE_BOUNDARY.md) uses a product-coordinate witness for each pair and intersects the resulting generic rank opens. This boundary is now proved in the inclusive statement and is not in the strict official H3 residual set.
2. **M, smaller first-axis cutoff.** For all \(a\ge10000\), there is no restriction on the allowed \(b,c\). [Effective proof](EFFECTIVE_FIRST_10000.md), with independently checked incidence, nodal and four-class transport estimates. It replaces \(10^8\); no unknown threshold is being relabeled.
3. **M, high ratios.** For all \(a\ge5,\ c>L,\ 250(E-b)\le19b\), no width cutoff is needed. The [full multibatch construction](FULL_MULTIBATCH.md) uses actual independent rank-one products and closed incidence. The remaining \(a=5,6\) follow by the [upper edge and exact integer arithmetic](UPPER_ARITHMETIC.md). Independently, \(b\ge4a^2,\ c\ge(a-2)b+1\) is sufficient throughout \(a\ge5\), as a separate high-ratio strip with an explicit quadratic rather than twelfth-power width bound. The [two return transfers](UPPER_LAST_OFFSETS.md) cover the last exact offsets when $h\ge(a-1)^2$, giving $c\ge(a-2)b-1$ for $b\ge\max(4a^2,(a-1)^3+1)$.
4. **M, controlled diagonal construction.** The four-class transport in EFFECTIVE_FIRST_10000.md §6 proves the allocation needed for its near-diagonal case without the asymptotic and large-sector gates of the previous proof. It does not remove the small-first-axis hypotheses in G70.
5. **O, exact finite remainder with respect to a stated union.** Combine the above with the pinned short, diagonal, \(a=4\) and explicit outer-width results. Possible unproved triples lie in
\[
 5\le a<10000,\qquad a\le b<(100a)^{12}<10^{72},\qquad
                       L<c<(a-1)(b-1).
\]
Exclude also every certified predicate in [the executable coverage catalogue](COVERAGE.md). Its complement is an exactly specified residual **of that catalogue**, not a claim to account for every specialized theorem and not an all-case proof. In particular the middle-ratio and small-axis residual after these exclusions is not proved away in this packet.

In each proved range a full literal tangent minor has integer coefficients and degree at most \(2abc\); coordinatewise interpolation gives the official bounded witness. Parameter counting, above, gives the equality of generic rank. No finite rank scan is used to establish the new general theorems.
