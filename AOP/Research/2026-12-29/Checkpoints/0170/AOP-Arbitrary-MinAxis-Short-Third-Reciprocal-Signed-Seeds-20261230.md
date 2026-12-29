# Genuine critical floors in the wide short-third regime

30 December 2026 JST. Mathematical proof using actual short-third width charts, no new numeric ranks and no Lean. Use a≥40000, a≤b<c<L=a+b−2. Write δ=L−c, s=c−b, D=a+s−2=2a−4−δ, S=2b+D, P=aDδ and J=4 floor(abc/S)−a(2b−δ). For a fixed width parity track put r0=(a(2b−δ)+J)/4. Then P/S−4<J≤P/S and exact expected deficit is (P−J S)/4. The true floor is independent on the whole b≥17a region. More precisely the proof covers all nonpositive J, and all b>3a with δ≤a/36 of either sign. It relies on the separate prior V24 full critical short-third span at b≤3a only to obtain independent literal seeds; it does not use a source ceiling result as a floor.

## 1. Independent seeds on every nonpositive true-floor track

If J≤0, then P/S<4, and since P≥a(a−1) while S≤8a whenever b≤3a, the target must have b>3a. Its J lies in {−3,−2,−1,0}. We prove an earlier b0≤3a of same parity with the literal r0 tangents independent, adapting source SEED_BRIDGE blob f3ba0cb102761e6370eb3f1bd75262088699031e under Friedland/Workstreams/RECT-H3/2026-12-15/linear-width-and-upper-color-second-layer/SEED_BRIDGE.md. The needed V24 b≤3a ceiling source is SHORT_AXIS_3A.md blob e20c78909371a13fc06c51ed8cfc401450ef8c06 with its pinned papers.

For any seed format where R critical full marks are known, let d_j be the generic dimension of j actual tangents. One generic R-tuple realizes all subset maxima. Submodularity therefore makes τ_j=S−(d_j−d_(j−1)) nonnegative, nondecreasing integers, whose sum is σ=R S−abc. If q=R−r0≥σ, no τ through r0 can be positive (then q+1 terms are already ≥1), so the actual r0 tangents are independent. This is exact deletion, not a choice of a favorable averaging bound.

If δ≥65, take the earliest same-parity b0∈{a,a+1}. For δ≥129 use P≥129a(a−1)>128a², and for 65≤δ≤128 use D≥2a−132>1.996a and P≥65aD>128a². As J≤0, the seed signed deficit exceeds P/4>32a²>S0² (S0<4a). Thus R−r0>S0>σ and exact deletion applies.

If 1≤δ≤64, choose q real on the positive-denominator interval
  (8+1/16)/δ ≤ P/(4q+J)² ≤ (8+3/25)/δ .
With X=P/(4q+J) this gives 4a<X<4.04a, since 2a−68≤D<2a. Positivity of q is automatic now (J≤0). The interval of q has length at least
  sqrt(Pδ) (23/400)/[8(8+3/25)^(3/2)] > 17δ
by sqrt(Pδ)=sqrt(aD)δ>1.4aδ, denominator factor (8+3/25)^(3/2)<23.2, and a≥40000. Thus it contains 17 consecutive integers of step δ. Let S_ref be the required S mod4 and F(q)=(X−S_ref)/4. On this progression F(q)+8q/δ decreases by between 1/16 and 3/25 each step, by the mean value formula. The shift 8q/δ is constant modulo integers, so within 16 steps it crosses such a shifted integer; at the crossing or first point below it, 0≤ceil(F(q))−F(q)≤3/25. Set S*=S_ref+4ceil(F(q)). It lies in (4a,4.04a+12/25], hence b*=(S*−D)/2 belongs to [a,3a], with correct parity. The slack of r0(b*)+q equals
  σ=(4q+J)(S*−X)/4 ≤ (3/25)(4q+J) ≤12q/25≤q.
It is also strictly less than S* because P/X<128a²/(4a)=32a and σ≤.12 P/X<3.84a. Thus this exact integer is the critical ceiling at the seed; deletion proves independence. The use of J≤0 only improves the original reciprocal arithmetic, and no finite trial over formats is required.

Now apply AOP-Arbitrary-MinAxis-Short-Third-Signed-Nonpositive-Track-20261230.md §1, the genuine G59 reverse-matching extra-column lift on the fixed J. This proves all these nonpositive true floors.

## 2. Positive J above the old wide cutoff

When J>0 and b>3a, at the greatest earlier same-parity b_max≤3a we necessarily have J S_max<P, since J S≤P at the target and S_max<S. Thus we are in the **independent** start branch of the archived uncapped SEED_BRIDGE theorem, not its alternative earlier saturated (ceiling-only) branch. The source's full critical b≤3a input yields the true rank-r0 start exactly as documented, and its arithmetic only needs this strict earlier inequality. In particular the whole seed bridge is legitimate for a≥40000.

Use the exact actual fixed-active-plane mixed Schur descent, SHORT_LINEAR.md blob 60cb9f76e46fc5d8d69b5f4c75f9a88540c5738e, same directory, §§1–3: it decreases actual corank by min(ν,J) whenever its dimension tier and J-capacity are met. No sign of the expected deficit is needed by that physical theorem. From the independent start the old conormal equals its positive expected dimension, and on the track through this true floor all expected deficits are nonnegative. They decrease by exactly J at every step. Therefore the lower dimension-count bound and the source lift's upper bound coincide at every step; this yields actual tangent independence at the target instead of only a ceiling saturation statement.

In particular for b≥17a all three exact tier gates and starts in SHORT_LINEAR §3 apply literally. Its upper residue tests use only 0<J<P/S+4, strictly implied here, and the second/third tiers' independent seed widths are earlier than 17a. In the first tier it uses the independent SEED_BRIDGE branch just justified. The scalar side condition J≤aδ/2 follows at once from J≤P/S, D<S/2. Hence no true floor in b≥17a is left out, whatever the sign of J.

For b>3a and δ≤a/36, one need only use tier 0 for positive J. Indeed D/S<1/4, J≤P/S<aδ/4≤a²/144<.00714375 a²≤C0, and the first-tier old-width inequality x=b+c≥2a+1 holds at every preceding step. Combined with §1 this also gives the stated uniform first band below the diagonal for all b>3a and a≥40000.

The result concerns strict c<L only. The moderate b≤17a bounded-aspect argument outside these slices is a separate signed positive-budget star theorem; this note does not count its candidates or claim all short widths without it.
