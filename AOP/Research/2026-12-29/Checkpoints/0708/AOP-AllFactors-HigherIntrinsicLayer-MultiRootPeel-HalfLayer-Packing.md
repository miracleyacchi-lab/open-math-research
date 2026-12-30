# Peel an entire q-block of rank-one constraints: improved partial bound, half number of intrinsic layers

Status: mathematical proof candidate for independent audit. Exact structured basis improvement and quantitative extension of independently passed HigherIntrinsicLayer-LinearBlocks-TriangularPartials-MultipleRanks.md and HigherIntrinsicLayer-Nonmultiple-BlockSlack-TrueJointRanks.md. New n_partial≤s² instead of a s, with full q-block quotient increments. Consequently all adjacent multiples and the same exact nonmultiple block-slack integer conditions (j,l≥2) hold for **1≤s≤floor(d/2)** (instead of d/4), d≥40,a≥162,d≤a≤b. Does not resolve small rounding room or arbitrary higher split blocks, no universal AOP/no Lean.

## 1. Genuine q-root peel with zero extra partials

Same rank-one section S(a,b,s)⊂A⊗B of codim u=a+b−2−s, q=s+1, dim k=M−u. a≥q+1,b≥q+1. True rank-one linear block components defined by assigning each rank-one constraint root to one of two vanish factors, giving actual factor dimensions (q,1) or (1,q). Generic points on them have true T_AB∩S dim q as in passed proof.

When a≥2q+1, peel q rank-one constraint indices P={1,...,q}, denote covectors ℓ_i,m_i. Let A'=∩_{i∈P}kerℓ_i, dimension a−q. The subspace S1=S∩(A'⊗B) is itself true structured S(a−q,b,s) with the other u−q constraints restricted, generic independent actual rank-one forms on A'×B (Vandermonde factor specialization or freely generic linear covectors). Its dimension difference to S is q(b−1). The projection
 π=(ℓ_1,...,ℓ_q)⊗id_B
 has kernel S1 on S and image in ⊕_{i=1}^q ker m_i by the q peeled equations. Dimensions equal q(b−1), so image precisely that direct sum. This is an actual linear projection on the original parameter family, not just root polynomials.

Set B*=∩_{i∈P}ker m_i, dim b−q. Choose a set R of b−q of the remaining constraint indices, such that their m restrictions form a true evaluation basis of B* (freely generic; enough indices u−q=a+b−2q−1≥b). Choose b−q−1 of R, call R_used, and for each its Lagrange point b_j∈B*, annihilated by all m_R except its own. Their span K_B has dim b−q−1. If b−q−1=0 there are simply no such points/blocks (valid). For each b_j, construct A-block by assigning B vanish set J=P∪(R\{j}), cardinal q+(b−q−1)=b−1; B fixed b_j. A vanish set I=complement, cardinal a−q, contains NONE of peeled P. Generic A block dim q with ℓ_P projection iso to C^q because its a−q constraints and these q peeled ℓ forms independent. Thus its actual image in S/S1 is C^q⊗b_j. These b−q−1 genuine q-block spans project directly to C^q⊗K_B.

Remaining quotient per row i∈P is ker m_i/K_B dim (b−1)−(b−q−1)=q. For each i construct B-block with B vanish J={i}∪R_used of cardinal b−q (=b−s−1). Its B space B_i dim q lies ker m_i, and intersects K_B in zero since m_R_used evaluate independently on their actual chosen Lagrange basis span. Thus B_i complementary to K_B in ker m_i. A vanish set I=complement of cardinal a−1 includes all OTHER peeled indices P\{i}; its fixed A point annihilates those ℓ, but ℓ_i nonzero generic. Therefore this genuine B-block projects only to row i, onto qD complement of K_B there. All q such B-block images independent modulo previous C^q⊗K_B. Combined dimension q(b−q−1)+q²=q(b−1), entire quotient. Choose each q independent actual pure owners in its block avoiding extra factor-root vanish. These linears give full COMPLETE q-block lift of every dimension in S/S1. No partial owner required in this q-root step.

All gates are genuine generic in freely varying independent rank-one constraints (linear form basis independence and exact cardinalities), including a nonempty Vandermonde realization: multiplication by ∏_{i∈P}(X−r_i) identifies Vandermonde S1, evaluation on peeled A roots gives actual quotient; Lagrange covectors on B* use remaining distinct evaluations. Generic chosen owners avoid each unused extra root, so their true matrix tangent intersection with S exactly their block by differential independent assigned hyperplanes. Thus actual independent basis/open/intrinsic relation structure preserved, not an assumption on arbitrary rank-one kernel subspaces.

## 2. Bound partial owners by s², retain triangular order

Reduce a by whole q steps until a0∈[q+1,2q] (base possible since a≥q+1), then peel exactly a0−(q+1)≤q−1=s single roots from base a=q+1=s+2. Base as passed: u=b, A-type blocks indexed by one root with B fixed Lagrange vectors, direct complete q-block basis. Each single-root peel contributes full q-blocks plus r=(b−1) mod q≤s partial owners with tangent subspace of s nonradial directions inside preceding actual span, as previously proved. Thus only these at most s single-root steps create partial owners:
 n_partial ≤s r ≤s².
Later whole q-root peels add only complete blocks, no new partials. All partials ordered chronologically with each w_{i,ℓ} in earlier owner span; subsequent complete block relations use only own block, no partial. Thus exact descending monomial isolation of partial-owner chosen-axis velocities from passed multiple/nonmultiple proofs remains valid. Actual full-block basis plus partial owner coordinates independent. Full constraint+owner family irreducible and product-GL equivariant, true tangent intersection dimension q at all chosen owners. Same genuine projected independence property (incoming augmented internally independent subsets total≤u, product GL rank orbit incidence and freely generic target rank-one constraint evaluations) carries over identically.

## 3. Adjacent multiples through s≤d/2

Let 40≤d≤a≤b,a≥162, (1≤s≤floor(d/2)), k=ab−A0+s, p=dk either adjacent critical integer, x=N/(L+d) with L=c+A0−1,N=abc. Then x≥k−1/d and true c=x(A0+d−1)/(M−x). As in passed fixed multiple theorem,
 v=c−k≥ k(d+s−2)/(u+1)>0,
because numerator with x=k−1/d is k(d+s−1)−(t+k)/d with t=A0+d−1 and k≥(t+k)/d. Thus c≥k, original core unbalanced, actual own true rank k(c+A0−s) and intrinsic ks as passed. u≥q since s≤a/2 and A0≥2a−2.

New packing with partial n≤s²:
 (u+1)a/k≤2/(1−2/a)<2.03,
 n(u+1)/k≤2.03s²/a≤1.015s.
Hence v−n≥[k/(u+1)](d−.015s−2).
Also floor(u/q)≥(u−q)/q and (u−q)/(u+1)>.65 because u≥1.5a−2,q+1≤.5a+2,a≥162. Thus full item capacity
 (v−n)floor(u/q)> .65 k (d−.015s−2)/(s+1) ≥ .65 k (.9925d−2)/(.5d+1)>1.16 k
(d≥40, minimum near d40 ratio>1.795 before .65). Number bins v−n≫q since k/(u+1)≥80 and bracket≥37.7. Therefore actual target packing gates for fixed multiple theorem all hold (complete owner count≤k, each partial own bin, full block owners cyclic distinct, ordinary other-source radial fill). That passed source-exclusive cycle and descending partial monomial proof gives true expected min(dN,dk(L+d)) for EVERY such adjacent multiple s≤d/2. No divisibility. More general fixed-p literal packing theorem remains as prior; here numeric region enlarged.

## 4. Nonmultiple block-slack arithmetic and exact gate through s≤d/2

For adjacent p=dk+j, 1≤j≤d−1, j,l=d−j≥2, k=floor x=M−A0+s with s≤d/2. High h=k+1, intrinsic s+1. Since a≥162 and s≤a/2, high block size s+2 requires h-layer base feasibility a,b≥s+3, true. Apply q-peel separately in each low/high family: n_low_partial≤s², n_high_partial≤(s+1)². Actual quotient u_low=u=A0−s,u_high=u−1. From x≥k, c−h≥k(d+s−1)/u−1>0, true c≥h. True original core own dimensions k(c+u),h(c+u−1), intrinsic supply low ks, high h(s+1), all original grouped slices deficient as below. e,κ,B etc true adjacency definitions unchanged.

All passed block routing of HigherIntrinsicLayer-Nonmultiple-BlockSlack theorem remains EXACT: partial directions from each source exclusively toward next same-type target (triangular unique monomial isolates despite complete block differences), low complete blocks all toward next low; high complete blocks first to next high and remainder to lows. Lower gate j ceil(κ/Q)≤l floor(e/Q), upper j floor(κ/Q)≥l ceil(e/Q), Q=(s+1)(s+2) full high block intrinsic count. Sufficient room≥dQ in relevant sign; no claim all residues. The proof only needs literal high full supply H_full>κ and target bin packing, which we now verify.

Let P=L/k ratio. t/(u−1)=(A0+d−1)/(A0−s−1)≤1+(1.5d)/(1.5d−3)<2.053, since d≥40,s≤d/2,A0≥2d−2. Since x<k+1, c<(k+1)t/(u−1), A0/k<.013, gives L/k<2.07. For s=1 sharper t/(u−1)≤1+(d+1)/(2d−4)<1.54, L/k<1.56. High partial fraction n_h/h≤(s+1)²/h≤(a/2+1)²/(.987ab)<.26. Hence H_full=(h−n_h)(s+1)>.74h(s+1)>L for s≥2. For s=1 new n_h≤4, H_full≥2h−8>L. Thus H_full>κ exactly, high demand h(s+1)−κ positive and fits all partial-owner directions. Low deficit positive.

Packing quantitative:
 max partial count of same-type source ≤(s+1)². Use u/k<.013 and a u/k<2.03. Then true worst number of available full-item bins is ≥
 v_min−(s+1)² ≥ (k/u)[d+s−1−2.03(s+1)²/a−u/k]
                   ≥(k/u)[d+s−1.013−2.03(s+1)²/a].
Floor full bin capacity ≥(u−s−3)/(s+2), ratio (u−s−3)/u>.65 because u≥1.5a−2,s+3≤.5a+3,a≥162. Need total full active labels ≤k+L/(s+1)+(s+2) for any low (its preceding low's complete owners plus high complete blocks; active high owner count ≤(s+2)ceil(e/Q)); high target total ≤h. Also (s+2)/k<.004. As in passed routing reserve each partial owner's bin (no other labels of that source), pack all preceding same-type complete owners even if unused directions and all assigned other high blocks, partners distinct in each block, ordinary other-source simple radial fill.

For d≥80, a≥d gives bracket ≥d+s−1.013−2.03(s+1)²/d. Concave quadratic in s has minimum on [1,d/2] at endpoint, both ≥.9925d−3.1 (at d/2 exact .9925d−3.043−2.03/d; a physical s integer only improves). Thus full item capacity
 >.65 k (.9925d−3.1)/(.5d+2)>1.15k.
For s≥16 need ≤[1+2.07/17+.004]k<1.15k. For s≤15 use sharper denominator≤17 in same capacity >2.9k, so even worst need≤[1+2.07/2+.004]k<2.04k fits.
For 40≤d<80, a≥162 and s≤d/2≤39.5, stronger ratio (u−s−3)/u>.85 (u≥322−39.5>282), and 2.03(s+1)/a≤.508. Thus bracket ≥d+.49s−1.53, and full capacity >.85 k (d+.49s−1.53)/(s+2)>1.8k (decreasing in s, use s=d/2, d=40 minimum). Here t/(u−1)≤1+(79+39.5)/(322−39.5−1)<1.422, L/k<1.44, so need ≤[1+1.44/2+.004]k<1.8k.
In both cases available bin count itself ≫q_high=s+2 (k/u≥80, bracket≫d), and u−1≥q_high, true. Thus all actual hypothetical item capacities fit; actual ordinary simple labels fill remaining scalar room as exact selected target deficit. No change to triangular monomial or whole-block exclusive movement proof.

Therefore all previous nonmultiple block-slack exact sign conditions valid throughout half-layer s≤d/2. This broadens true fixed adjacent multiples and nonmultiple with adequate integer block room only; tiny-room/perfect needing split higher blocks not claimed, nor j1/l1 or global AOP. No Lean.