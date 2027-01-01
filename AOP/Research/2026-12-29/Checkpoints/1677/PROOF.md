# Large-remainder extensions by retaining the larger actual factor

2027-01-02 JST. Mathematical scope extension, no new rank computation. Both statements consume the literal accepted split-section inductions (CP1642, lower f03c9d6e152889ac34bac3dd0edc60773064c84790df6e1975222486018f847a; upper 8d63ce4f7e979d1e6d0dde8493c253b9dc37afb535961417b6f8c66da8b41a85). Instead of starting from a nearly equal small core and enlarging both axes, keep the final larger physical factor throughout, and grow only the smaller axis. This gives complementary high remainders beyond prior B-based capacities. No claim gaps vanish when these explicit guards fail.

Use actual (4,B,A), A>=B, G=A+B+1,P=4AB, h>=2 integer, b_h=2h+1, all-C fixed n ordinary+ C-axis-only aux. Each conclusion is exact rank min(PC,Cn+tG), 0<=t<=n.

## 1. Lower-half large r

Set H=hG+r. Assume
    A+2h+2 <=2r <= A+B,
    r+ceil(h/2) <= A.
(The upper 2r bound gives r<G/2.)
Choose literal base A0=A, B0=2r-A-1. Then 2h+1<=B0<=B-1<=A and G0=A+B0+1=2r, H0=(h+1/2)G0=(2h+1)r. CP1642 §2 gives exact all-C half-integer-ratio base: actual binary external slabs with ordinary population2h+1<=min(A,B0), genuine all-own local oracle, singleton h/h+1 projected core stars. No new base calculation.

Only grow B0 to B by actual SINGLE word steps with retained matrix factor A (other physical axis). At each step H += h, G +=1, invariant H-hG=r, ratio nonincreasing. The CP1642 physical split-section lemma requires retained width B' (here A) satisfying h+2L<=2A, h,L<=A-1, where maximum per-label target budget L<=r from the direct packet formula. All follow r+ceil(h/2)<=A and h>=2, with r>=h by lower bound. At base P0-2H0=4AB0-(2h+1)(A+B0+1)>=2(2h+1)^2-(2h+1)>=h: monotonic in A,B0 on both>=2h+1, evaluate at lower bounds. Thus n0>=H0+h; each growth n+=4A-h and H+=h preserves it, so intrinsic direct packet old central labels exist exactly as CP1642. All actual section, Rado, raw mark independence and grouping premises unchanged. This proves claimed final H for all C.

In particular if A-B>=2ceil(h/2), at the extreme upper integer below H/G=h+1/2 the second guard automatically holds, because r<=floor((A+B)/2). The first guard does require sufficient r (approximately A/2). For near rectangular A≤2B-2h-2ceil(h/2), this new large-r band begins no later than 1 above the prior B-based lower band top B-ceil(h/2). Hence their union, with separately tiny-r initial bases accepted and these h, fills the relevant one-sided half ratio interval up to the exact stated endpoints, including the below-half seam with G odd when dimensional difference guard holds. For A much larger or A≈B with insufficient capacity, no coverage claimed beyond union.

## 2. Upper-half large r

Set H=(b_h G+r)/2, r≡G mod2. Assume
    A+h+2 <=r < G,
    r<=2A-4b_h-7.
Choose literal base A0=A, B0=r-A-1. Then B0>=h+1, B0<B, and matches parity B (r≡A+B+1). Also A>=B0. G0=r,H0=(h+1)r, exactly integer ratio. Accepted upper-half §2 base genuine h+1 stars/aux pure filling gives all-C. Its sufficient old population bound n0>=H0+b_h holds directly: monotone left side P0-2H0=4AB0-2(h+1)(A+B0+1) in B0 (since A large), value at B0=h+1 is 2(h+1)(A-h-2)>=2h+2>=b_h, because A>=h+3 by upper r guard.

Only grow B0 to B by actual TWO-word blocks with retained factor A. At each step G+=2,H+=b_h, invariant 2H-b_h G=r, ratio nonincreasing. The accepted upper-half physical split lemma requires retained width >=ceil((r+1)/2)+2b_h+2; holds from r<=2A-4b_h-7. The exact direct packet target capacities (including upper partial r/d+1) are unchanged. n>=H+b_h preserved since n growth8A-b_h and H growth b_h. Thus all accepted actual rank and physical shared label arguments apply at every step, giving final rank at stated H.

In particular for sufficiently elongated proportional A relative to B, this covers upper remainders much larger than prior bound2B-4b_h-7, and reaches immediately below ratio h+1 when A-B>=4b_h+7 (r<=G-1=A+B, parity closest is G-2). For moderate A<=2B-4b_h-h-9 the first guard meets prior upper band from small r (correct parity step2), so the union above covers up to stated endpoints. These are exact sufficient intervals, not proof that every ratio or aspect is covered.

No H3 Lean work, no extra computation. Independent review only needs check the new base choice, parity, sign/population and retained-width inequalities and reuse of exact accepted local growth theorem, not repeat either accepted geometry.
