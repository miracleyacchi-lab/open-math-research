# Signed FOLDED near the very-wide seam and a sharper aspect threshold

30 December 2026 JST. Paper arithmetic on the independently reviewed true-floor FOLDED_CROSSES gates, no numerical seeds or Lean. Use 4≤a≤b<c<(a−1)(b−1), L=a+b−2, r=floor(abc/(L+c)), E=ab−r, Q=E/L and x=E/b. The exact sufficient geometry used is §§1–2 of AOP-Arbitrary-MinAxis-Signed-Folded-Crosses-20261230.md, original immutable FOLDED_CROSSES blob ddf7dd0bc0b206ca2cd3a5d507b225d5e8c0bcba. The scalars h=ceil x, n=(k−1)b−E, U=L/(c−L), W0=a+k−3, C0,C_s,C_b are as in AOP-Arbitrary-MinAxis-Signed-Folded-Aspect-Free-High-20261230.md.

## 1. Lowering the aspect-free upper threshold

In regime Q≥20, a≥40Q+80, b≥9(Q+1)², choose the same k=max(h+1,ceil Q+8). Then k≤(7/3)(Q+1), h≤2(Q+1), so k(h+1)+h≤5(Q+1)². Since n/b≤8 and a−k≥38Q+71, the geometric margin ≥(a−k)4/9−8h>0. Also b>2k−2. The original rank hypotheses E>L,E<ab/2,r−1≥c are as before. We still have U≤1/18 and W0/c≤15Q/(4b); the latter is <.019 because Q≥20 and Q/(Q+1)² decreases there. Thus W0/(c−W0)≤5Q/b. Here C_s=C0 with C0−Q≤(20/19)(19/18)=10/9. The added term (Q−1)W0/(c−W0)≤5/9. Since 2k/b≤(14/3)/(9·21)<.025, the outside factor adds at most
  (40/39)(7/3)(Q+1)(Q+2)/b ≤ (40/39)(7/27)(22/21) < .279.
Consequently C_b<Q+2<k. This is a genuine signed floor sufficient gate.

For a≥100000 and a≤b<a², the aspect-union corollary of the cited high note improves its a≥10^7 to a≥100000. For the branch S(L)=100, outside the prior cubic union Q+1<101+1/L, whence b≥100000>9(Q+1)² and a≥40Q+80. For S(L)>100, outside that union Q+1<(2b)^(1/3)+26 and Q<1.001 a^(2/3)+25 (use L<a²+a). Then b≥9(Q+1)² because b^(1/3)>46 and 9(1.26+26/46)²<46; a≥40Q+80 because a^(1/3)>46 and 40.04+1080/a^(2/3)<41. Use §1 for Q≥20; for 5/4≤Q≤20 use original high note (I) directly, because b≥100000≥64·21². The small-Q theorem (II) and charged/f1 are unchanged. In total all a≥100000,24a≤b<a²,L<c in strict balance have true floor; for b<24a only 1≤E−L<10L/a<250 remain in this particular proof.

## 2. Arbitrarily wide b≥a³/65: full above an O(b/a) shoulder

Now a≥100000, b≥a³/65, c≥2b. If Q≤a/4, use the previous signed wide FOLDED/charged/f1 union because b≥a². Suppose Q>a/4. Always Q<a/3, since
  a/3−ab/(L+c) ≥ a(a−2)/[3(3b+a−2)] ≥ a(a−2)/(12b) > 1/L.
And 0≤x−Q≤a²/(3b)≤65/(3a). Hence h<a/3+5/4. Choose k=h+2. In particular n/b=h+1−x∈[1,2), b>2k−2, and η=(k(h+1)+h)/b=(h²+4h+2)/b satisfies aη<8 by b≥a³/65 and h<a/3+2. Thus b≥k(h+1), and the row sufficient margin is exactly
  (a−k)(1−η)−h(n/b) = a−3h−2+hγ−(a−k)η,
  γ=x−(h−1) ∈ (0,1].
Because h≤a/3+5/4, this is positive whenever γ≥56/a: the first term a−3h−2>−5.75, hγ≥14, and (a−k)η<8.

At arbitrary c≥2b we have U≤(b+a−2)/(b−a+2)≤1+195/a²; since Q>a/4, C_s=C0 and C0−Q<2+9/a. Also W0≤1.34a, so W0/(c−W0)<.68a/b and the added inner term is <15/a. The multiplicative correction is ≤(.335a/b) times its inner argument <.334a, hence <8/a. Indeed k−1=h+1<.334a, b−2k+2>b−.668a, and x−Q≤65/(3a). Consequently C_b−Q<2+32/a. It follows that whenever
  56/a ≤ γ ≤ 1−33/a,                                                 (S)
we have both strict scalars because k−Q≥k−x=3−γ≥2+33/a. This proves the true floor from the original signed FOLDED criterion on all these wide formats.

If c≥2b+ceil(256b/a), no residue restriction at all is needed. The improved absolute bounds are
  x < a(1+a/b)/(3+256/a)+1/b ≤ a/3−28,
  U ≤ (1+65/a²)/(1+256/a−65/a²) ≤ 1−250/a .
For the first inequality subtract from a/3 to get at least (256/3−a²/b)/(3+256/a)−1/b>28. For the second expand the product on the right; the excess over its numerator is 6/a−64130/a²+16250/a³>0. Thus h≤a/3−27, so the row margin is positive even at γ=0. Now C0−Q ≤(2−250/a)(1+1/(a/4−1))<2−241/a. The earlier <15/a and <8/a corrections still apply, so k≥Q+2 strictly suffices. This includes the entire high shoulder together with the old Q≤a/4 range, with no c-bound except strict balance.

## 3. Sharply described wide residual instead of a global claim

Combine with early all L<c<2b for a≥100000, the full infinite wedge a²≤b≤a³/65, and §1 for smaller b. Outside those already covered areas, any remaining very-wide format (b≥a³/65,c≥2b) must satisfy Q>a/4, c<2b+ceil(256b/a), and fail (S). Thus x lies in slabs
  x∈(j−33/a, j+56/a) for an integer j.
Inside that shoulder we have Q>a/3−29: use Q≥ab/(L+c), L+c≤3b+256b/a+a and difference ≤(256+a²/b)/9<29. As x∈[Q,a/3+65/(3a)), the integer j lies in an interval of length <32, so at most 32 such slabs arise. The number of c integers per slab, for fixed a,b, is ≤1424b/a²+2: x differs from aL/(L+c) by <1/b; throughout the shoulder L+c<4b and its derivative has magnitude ≥a/(16b). Thus a slab's preimage has diameter ≤(89/a+1/b)·16b/a. This is analytic localization of the remaining formats, not a pointwise certification.

In addition every such candidate's canonical size is large (f(s+1)>E gives s>Q−1), so signed positive V4 and both negative theorems further require
  Y=E−sL≥W=s(s−1),  Y²+2WY>(s−21)LW,  G>(q+1)W,
where J=L−Y, q=floor(L/J), G=(q+1)J−L. In particular no format with J²≤LW survives. The slab-and-negative intersection is not proved defective and must not be called closed. The other near-edge small-f families from §1, c≤L, smaller a, ceilings and more factors remain separate. No conclusion beyond these exact domains is asserted.
