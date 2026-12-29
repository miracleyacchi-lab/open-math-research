# General even-square critical floor independence, all sufficiently large widths, with actual paired-strip proof
30 December 2026 JST. This closes the matching lower rank for the new unconditional eventual even-square ceiling theorem in AOP-2-General-Grid-Double-Tilt-Unconditional-Receiver-Core.md. No archived H2 proof or finite seed used. Square even a=2s≥4, every sufficiently large integer b=c; not general nonsquare or odd-axis proof.

## 1. Direct actual tangent independence at the baseline lower rank for ALL b≥s

Let s≥2, d=s−1, b≥s and t=b−d≥1. A=⊕_{i=1}^s A_i, each dim2; B,C dimension b=t+d. Use exactly t actual pure marks in each A_i, arbitrary independently variable nonzero first vectors supported in A_i and B,C vectors. Total r=s t. Prove genuine tangent rank r(2s+2b−2) (parameter-count independence).

The full tangent span decomposes by A_i direct summands: at pair i, all its own actual tangents in A_i⊗B⊗C, and all foreign marks give their two-dimensional A_i first-arm contributions A_i⊗y⊗z (the B/C arms remain in their own A groups). This is exact direct-sum projection: a first-arm direction in A is freely split into the A_i directions, so no constraints between groups. Need each pair projected span expected max.

For ONE fixed i specialize its t own marks to x_h=(1,λ_h) in A_i with distinct λ_h, y_h=z_h=e_h for h=1,...,t. Split B and C into t head and d core coordinates. A pair-valued conormal bilinear form H annihilates those own tangents iff:
* own-head by own-head entries zero: diagonal via A arms, offdiagonal by two independent x_h,x_j B/C arm conditions;
* own row h by C-core strip takes values in line w_h=(−λ_h,1) annihilating x_h; write w_h φ_h(V) for scalar covector φ_h on C-core;
* B-core by own col h strip w_h ψ_h(U), scalar ψ_h on B-core;
* core×core F arbitrary A_i^*-valued bilinear form dimension 2d².
Thus exactly 2td independent strip variables and 2d² core variables remain.

If t≥2 choose fixed cyclic derangement σ(h)=h+1 modulo t. For fixed i, the other d=s−1 pairs contribute their t marked labels h. Specialize each such foreign mark to
  y_{j,h}=e_h+U_{j,h}, z_{j,h}=e_{σ(h)}+V_{j,h},
where for every h the d vectors U_{j,h} (j≠i) are a B-core basis and V_{j,h} a C-core basis. These are ordinary independently assignable actual tails. Foreign first-arm annihilation at pair i gives exactly two scalar equations per external label:
  w_h φ_h(V_{j,h}) + w_{σ(h)} ψ_{σ(h)}(U_{j,h}) + F(U_{j,h},V_{j,h})=0.
Since w_h,w_σ independent, these prescribe the two displayed scalar evaluations uniquely for any F. For each h the V-basis solves all φ_h and U-basis all ψ_σ(h); σ bijective. No restriction on F, no remaining strip kernel. Hence pair projected conormal dimension exactly 2d². Pair rank 2(b²−d²)=2t(b+d)=t(2b)+2(s−1)t, equal to the sum of own local tangent parameter dimensions and all foreign two-dimensional first arms. This deterministic specialization proves the rank-open nonempty on the common irreducible actual supported-A_i factor space. Same for each designated pair with its own possible witness; all finitely many rank opens intersect. We do NOT require their different derangement specializations to hold simultaneously.

If t=1, b=s: take s marks on diagonal long coordinates with arbitrary A vectors x_i in disjoint A_i (nonzero independent), y=z=e_i. Each diagonal cell full A, each offdiagonal cell spanned by two independent x_i,x_j. Rank = s(2s)+s(s−1)*2=s(4s−2), exactly r(a+2b−2); this also works directly without pair-strip derangement.

For t≥2 add up s pair ranks: total codim 2s d². Algebra:
  2s b² − r(2s+2b−2)
  =2s[(t+d)^2−t(s+t+d−1)]
  =2s d²
since d=s−1. Thus generic tangent rank equals the parameter dimension r(2s+2b−2), independent for EVERY b≥s at r=s(b−s+1), with no need for actual donor transfer or residue restriction. Note r is a lower baseline, not necessarily floor for small b.

## 2. Independent alternative regular-grid floor proof on multiples s

Set R=C=s, K=s(s−1), receiver complete s×s and keep only s diagonal matching labels. Receiver diagonal codim ν=2s(s−1)^2=K(a−2) by direct row/col cell count. Add n complete s×s donors with freely generic A labels, no equality or circuit constraints. For each donor col and row there are exactly s(s−1)=K distinct true ordered neighbor relations. Under simultaneous actual external B/C tilts into receiver, the first-order rank-open proof from Double-Tilt note §2 applies at full capacities now no excluded duplicate label: choose projected quotient basis, distinct neighbor vectors and shared tilt differences by that note. Every donor diagonal and inter-donor cross full, every receiver-donor cross quotient K filled in both orientations. Receiver diagonal may retain deficit ν, no second-order repair needed. Total shape b=c=s(n+1), marks r=s²(n+1)−K, rank≥N−ν. Parameter slack exact N−r(a+b+c−2)=K(a−2)=ν, hence equality. This gives independently genuine lower rank for multiples s, and §1 removes all residues directly.

## 3. Exact critical floor and all-rank consequence

For a=2s, b=c and d=s−1, exact expected ratio
   ab²/(a+2b−2)=s b²/(b+d)=s(b−d)+s d²/(b+d).
With b+d>s d², correction strictly between 0 and1, so r=s(b−d) from §1 is the true dimensional FLOOR and r+1 is the true dimensional CEILING. The unconditional Double-Tilt theorem §5 for even square provides actual full tangent at r+1 for all sufficiently large integer b (all residues), independently of archived H2. Therefore beyond the explicit max of its donor threshold and b+d>s d², both critical ranks are expected. For every smaller r'≤r generic tangent independent: from one independent concatenated tangent tuple at r, select any r' marks—their tangent subspaces each expected D and direct sum; this gives witness and generic expected. Every larger r'≥r+1 full by appending arbitrary marks. Thus full expected ALL secant dimensions at all sufficiently large (2s,b,b), s≥2. This is a mathematically valid all-rank theorem in that region, not a claim all prior unknown square widths, not an all-AOP resolution, and no Lean or literature priority claim.
