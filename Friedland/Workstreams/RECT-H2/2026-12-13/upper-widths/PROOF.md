# A bound at the upper edge and a second rectangular selection

Use the notation of simultaneous-interpolation/PROOF.md. In the equal-owner case take r to be the prescribed ceiling and put a=2b−r, u=r−c, g=3r−5b and d=4c−3r. The binary chart applies when the two quotients are zero. In that case a+d need not be bounded, but the rank budget satisfies
\[
 ad-gu=3bc-(b+c)r\le r.
\]

## Remainder bound

Assume ad>r and a(d mod u)≤r. Choose k=min(g,a floor(d/u)). Either the displayed rank budget or division with remainder gives ad≤ku+r. In particular k>0. Setting n=1+floor((k−1)/a) gives a(n−1)<k≤g, k≤an and un≤d. SlotWidth.remainder applies the simultaneous interpolation lemma.

## An infinite upper region

If (2b−c)²≤4r, every allowed instance is covered. For b≤29 use SlotWidth.to29. For larger b, use the existing adjacent case and the original quotient tests first. If both quotients agree and are positive, then b≤3a and c≤3u, hence 3b≤4(2b−c). Squaring contradicts (2b−c)²≤4r and r≤2b. The remaining quotients are both zero. We have a+u=2b−c, so 4au≤(2b−c)²≤4r. This implies the remainder bound. SlotWidth.upper gives the required grid conclusion.

## Restricting the right high inputs

For m≤u we may use m high blocks and extend their weights by zero to all u. Taking the corresponding submatrix gives exactly the old rank test on m blocks. The actual right parameter still uses all u high groups and d low groups. Thus mn≤d, k≤min(g,an), a(n−1)≤2g and ad≤km+4u+d suffice under the same positivity hypotheses. See PoleCompression.slots_sub.

For instance at (30,44), take r=53, a=7, g=9, u=9, d=17, k=9, n=2, m=8. Then 119≤72+53. OuterRange.Test always tries n=ceil(g/a), k=g, m=min(u,floor(d/n)). OuterRange.to32 covers all allowed c up through b=32, using kernel evaluation only for the integer tests above b=29. OuterRange.iff_remaining reduces rectangular H2 to the explicitly printed remaining family. The proof has no conclusion for (33,48) or (53,62).

Compile UpperWidths, RestrictedCols, OuterRange, OuterAudit after RoutedWidth.
