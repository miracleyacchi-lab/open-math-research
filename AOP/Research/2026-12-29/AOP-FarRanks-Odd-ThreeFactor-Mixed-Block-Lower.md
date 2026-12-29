# Odd 3-factor block dimensions via 3D final slice; no parity loss below critical

Characteristic-zero explicit extension of AOP-FarRanks-Arbitrary-Aspects-Explicit-Recursion-And-PerfectFamilies.md. Same Lickteig-style physical subspace grouping. Gives actual lower bound without even rounding, useful for c=A equal-rounding perfect exception and explicit future formalization. Prior independent 3-factor complete results may subsume specific large-scale choices; no priority claim.

## 1. Parameters and grouping

Actual affine dims 3≤n≤m≤l (no parity restrictions). Let t=floor(nm/(n+m+l−2)). Since n>2 and l≥m, x=nm/(sum−2)<n/2, so 2t≤n−1 and t≤floor(m/2). Target r=l t. If t=0 vacuous; otherwise positive. Split C dimension l into 2D blocks and, if l odd, ONE 3D block (l≥3). In each block dimension d_C put d_C t full marks fixed C factor subspace. For one chosen C block specialize B dimension m into 2D blocks and, if m odd, one final 1D block. Put d_C own marks in each of t distinct B2 cells, none elsewhere (B1 always no own). Foreign C-block marks r−d_C t can be specialized into arbitrary B cells with q_j counts. Each cell actual projected tangent terms:
 own p0=0 or d_C full,
 p=d_C t−p0 B-direction partial spaces from other B cells of same C block (each dim B_cell),
 q_j C-direction partial spaces from foreign C blocks (each dim d_C).
As prior, local witnesses on fixed B labels intersect common opens; then different convenient B specializations for each C block witness nonempty opens in common C-partition parameter space. Exact tangent source decomposes by physical C/B coordinate subspaces. It suffices local independence and enough foreign q capacity.

## 2. C dimension2, B dimension1 extension and total capacity

B2 cells identical prior proof: own0 with p=2t B2 arms, q≤2n−2t independent; own2 with p=2t−2 B2 arms, q≤n−2t independent (explicit opposite binary endpoints and A owner slices). If B1 cell empty, ambient A(n)×C². p=2t B1 arms are simple pure lines, q C2 fibers (A vector tensored C whole). Choose q independent A coordinate slices full C², and p simple pure basis lines in other slices; independent whenever q≤n−t (exact count). Let m=2J or2J+1, t own B2 cells. Total q capacity for C2 block
 t(n−2t)+(J−t)(2n−2t)+(m−2J)(n−t)
 = nm−(n+m)t.
Required q_total=(l−2)t≤capacity by (n+m+l−2)t≤nm. Thus any C2 chosen block full expected INDEPENDENT rank (not necessarily ambient full).

## 3. C dimension3 local cases

B1 empty: ambient A×C³. p=3t simple B1 pure lines, q C3 fibers. Choose q distinct A slices full C³, p basis pure lines in rest; independence q≤n−t.

B2 empty: ambient A×B²×C³. p=3t B2 partial planes; assign groups of THREE B2 arms to t A slices, choose their C factor vectors independent basis, each slice full6. Remaining n−t A slices each allow TWO C3 arms with independent B vectors. Thus independent q≤2(n−t).

B2 own3: ambient A(n)×B²×C³. Choose actual three owner A factors distinct coordinate e_0,e_1,e_2. Choose binary B directions b_0,b_1,b_2 pairwise nonproportional, C owner factors c_0,c_1,c_2 coordinate basis. Write g_j=b_j⊗c_j. At owner A slice j, its own binary/ternary B×C affine tangent has dimension4 (B dim2+C dim3−1). Other two owners' A derivative lines g_s project independent into its normal quotient (B/span b_j)⊗(C/span c_j) dim2: B projections nonzero by distinct directions, C vectors independent for other s. Thus owner slice has exact independent full6 columns. At each remaining A coordinate slice, three owner A-derivative lines G=span(g_0,g_1,g_2) independent, dim3. Residual Q=(B⊗C)/G dim3 identified by each C basis column projected to 1D B/span b_j. 

A projected C-arm b⊗C has all three coordinate lines independent if b differs from b_0,b_1,b_2, hence full Q dimension3. A projected B-arm B⊗c where c=Σ x_j c_j with all x_j nonzero is plane given by image b↦(x_j ℓ_j(b))_j, ℓ_j nonzero covector on B annihilating b_j. Pairwise nonproportional ℓ_j, unique relation among them all coefficients nonzero; plane normal therefore proportional to (ν_j/x_j), all ν_j≠0. As c varies, normals cover all projective covectors with all coords nonzero. Thus can choose three projected B-arm planes L1,L2,L3 with L1,L2 independent normals f1,f2 and L3 avoiding their common 1D kernel (open nonempty). Across TWO free A slices take actual A factors e_u,e_v,e_u+e_v for these three B arms. First two give L1 in copy u and L2 in copy v, independent. Third quotient map L3→C² via f1,f2 independent invertible (kernel L3∩ker f1∩ker f2=0), so all six B-arm columns independent in the two residual Q copies. Genuine A factors and actual C choices as above. Hence pack each group of3 B arms into2 free A slices; p=3(t−1) multiple3 uses exactly2(t−1) among n−3 available. Remaining free slices each accept one C3 arm filling Q. Independent all local columns if
 q≤n−3−2(t−1)=n−2t−1≥0
 by t bound. Counts match r3 own tangent dim3(n+3) plus 2p+3q local expected.

## 4. C3 block total capacity and proof

m=2J or2J+1. t own3 B2 cells, J−t empty B2 cells, possible B1 empty. Total q capacity:
 t(n−2t−1)+(J−t)(2n−2t)+(m−2J)(n−t)
 = nm−(n+m+1)t.
Required q_total=(l−3)t≤capacity iff (n+m+l−2)t≤nm, holds. Integer allocation possible. Local independence witnesses each preserve fixed own/foreign label positions, finite common opens as §1. Thus full C3 block independent. All C2/C3 blocks independent on common C-position mark open, total actual tangent columns independent at r=l t. Delete whole marked points for all smaller ranks.

We have therefore exact LOWER independence bound for arbitrary integer n≤m≤l,n≥3:
 L_3 = l floor(nm/(n+m+l−2)).
No round-down parity loss. The upper far bound of prior even round-up proof sufficient elsewhere; here no arbitrary upper ceil near x (though same local capacities prove upper whenever 2 ceil x≤n−1 and enough B blocks, not needed). Field characteristic zero. All local witnesses explicit, no unsupported count extrapolation. This may be known in Lickteig-style literature; no priority claim.

## 5. Consequence for c=A in m=3 perfect family

Take m=3 base positive ODD slopes α≤β≤γ, A=α+β+γ odd, P=αβγ, choose odd nscale divisible A sufficiently large. c=A, T=P nscale²/A odd, d=(2c−A)nscale+3=A nscale+3 even. Base dims n=α nscale,m=β nscale,l=γ nscale. Integer t0=αβ nscale/A since nscale divisible A, and true x0=nm/(n+m+l−2)=αβ nscale²/(A nscale−2)>t0. Hence floor x0≥t0 and L3≥l t0=P nscale²/A=T. Desired 2k=T−1 actual independent, k+1≤T independent. Thus relaxed equal-rounding perfect theorem applies c=A too after same eventual partition/direct conditions. This is self-contained alternative to inherited complete large-3-factor proof mentioned by parent, if preferred for later Lean. No full 3-factor critical rank claim from this bound.
