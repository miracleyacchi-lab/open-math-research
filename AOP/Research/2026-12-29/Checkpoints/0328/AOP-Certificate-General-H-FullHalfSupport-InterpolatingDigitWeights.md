# Genuine designated-owner polynomial support through the full physical half product

This removes the special additive lower-prefix capacity u(S+1)−1 from AOP-Certificate-General-H-OwnerGraph-Selected-LowerPrefixes.md and AOP-Certificate-General-H-WeightedLinks-FreeOwnerPolynomial-AllSigns.md. The tilted actual graph and its rank proof remain unchanged. The new construction supplies suitable additive exponent weights for every support size C≤H≤M/2−1.

## 1. Integer digit-weight feasible intervals

Let W have even chosen physical factor 2u and remaining factors with dimensions d_j=v_j+1≥2, j=1,...,l. Set M=2u∏ d_j, v=Σ v_j≥1, w=2u−1+v, C=w−1. For each remaining factor choose digit weights a_{j,k}, k=0,...,v_j, with a_{j,0}=0 and the following linear inequalities:
(i) within each factor a_{j,k}−a_{j,k−1}≥1;
(ii) between factors a_{j,1}−a_{j−1,v_{j−1}}≥1 (j≥2);
(iii) every within-factor gap a_{j,k}−a_{j,k−1}≤1+Σ_{i<j}a_{i,v_i}.
The first factor consequently has weights a_{1,k}=k. Conditions (i),(ii) say all nonzero single-digit weights are globally distinct consecutive-ordered blocks (not necessarily consecutive integers).

Write S_prev=Σ previous maximum weights. If the sumset of earlier factors is [0,S_prev], adding factor j gives the union of integer intervals [a_{j,k},a_{j,k}+S_prev]. By (iii) they touch or overlap successively, starting with 0. Hence their union is [0,S_prev+a_{j,v_j}]. Induction gives the full lower sumset [0,S], S=Σ_j a_{j,v_j}. For each exponent choose one actual lower coordinate word of that weight; for each nonzero single-digit exponent require the chosen word to be exactly its prescribed individual neighbor. These requirements are compatible because all those exponents are distinct. The prefix of length at least m_*+1, m_*=a_{l,v_l} the maximum single weight, includes every genuine single-digit neighbor, and exponent1 is always an individual neighbor.

For such weights, choose u upper groups with lengths L_0≥m_*+1, L_k≥2 for k>0, each ≤S+1. Their possible total selected half counts q' are every integer in
   [m_*+1+2(u−1), u(S+1)].
The interval is nonempty since S≥m_*≥1: its endpoint difference is (u−1)(S−1)+(S−m_*)≥0. Every intermediate integer is attainable by increasing lengths one at a time. Use actual lower prefixes in each upper group and cumulative preceding lengths for upper digit weights. Then retained exponents are exactly 0,...,q'−1 and all full physical tangent digit variations occur in base group. Rotate old1,...,old(q'−1),old0 as before; genuine endpoint adjacency holds since old1 and old0 differ by one physical digit.

## 2. Connecting all support sizes without a width sweep

Two feasible collections of integer weights are:
- initial consecutive single blocks b_{j,k}=Σ_{i<j}v_i+k, from the earlier source;
- final mixed-radix weights c_{j,k}=k∏_{i<j}d_i.

For the initial weights, the gap from zero to first nonzero in a factor is at most 1+Σ previous maxima, and subsequent gaps equal1. Block separation and all lower gaps hold. For mixed radix, previous maxima sum to ∏ previous d_i−1 by telescoping, so every consecutive gap equals exactly 1+that sum. Adjacent blocks are separated by at least1. Also c_{j,k}≥b_{j,k}, since ∏ previous d_i≥1+Σ previous v_i.

Interpolate continuously a^real=(1−θ)b+θ c, 0≤θ≤1. All displayed inequalities are linear, so hold at every real interpolation point. Set integer a_{j,k}=ceil(a^real_{j,k}). Inequalities (i),(ii) are preserved because ceil(x)−ceil(y)≥1 whenever x−y≥1. For (iii),
   ceil(x)−ceil(y)≤ceil(x−y)
      ≤1+ceil(Σ previous real maxima)
      ≤1+Σ previous ceil(maxima).
Thus every rounded interpolation point is a feasible integer collection. The weights are monotone nondecreasing, and there are finitely many rounding events. At each transition the maximum single weight m_* increases by at most one, because its unrounded value is continuous and linear; simultaneous events in other digits cause no larger step in m_*.

At the initial weights m_*=v, so the lower endpoint of the support interval is exactly v+1+2(u−1)=w. The upper endpoint is at least w as shown above. At every consecutive rounded collection, the new lower endpoint is at most one above the previous lower endpoint, hence at most one above the previous upper endpoint. The upper endpoints are nondecreasing (S is). There is therefore no integer gap in the union of all these support intervals. At the final mixed-radix collection S+1=∏d_j, so the last upper endpoint is u∏d_j=M/2. This proves existence of a genuine additive support for every integer q'∈[w,M/2], equivalently C≤H=q'−1≤M/2−1. No search over tensor formats is used; this is a finite constructive weight interpolation for the stated arbitrary core.

## 3. Actual graph and rank consume unchanged

The proof of V_W=X+shift(X)+(shift−I)Y dimension w in AOP-Certificate-General-H-OwnerGraph-Selected-LowerPrefixes.md used only: (a) consecutive cyclic upper groups of length at least2, (b) all actual individual lower digit directions present in base group, (c) additive exponent value for each word, (d) weight1 and base present in each group. These all hold above. In detail, if (shift−I)f lies in X+shift(X), constant differences along the base group force f(j)=j t at every base group exponent j including every individual digit weight. By additivity this holds at every selected word of every group. The boundary/interior relation Σ(B_k−A_k)=0 then gives q' t=0. Thus the same zero intersection and injectivity hold. For u=1 the constant space and cyclic difference zero-sum argument equally hold. Rank w and inclusion of Pτ unchanged.

Consequently use exactly the actual weighted-link graph and freely chosen owner A polynomial of AOP-Certificate-General-H-WeightedLinks-FreeOwnerPolynomial-AllSigns.md (including its notation clarification). The physical Fourier moment coefficients still agree after rotation by a common scalar because τ^{q'}=1 and the selected exponents remain additive. Every graph/link vector is genuine pure, every private endpoint binomial genuine by adjacency. The same mixed repair proves for EVERY H with C<H≤M/2−1, P=(M−1)n−H≥1, one owner, signed e and m≥2, the exact expected rank at n≥min(H−C,H−C+e) when H−C+e>0, and without that width gate if H−C+e≤0. For H=C the graph has zero owner coker and its direct packet rank gives both signs with no repair: the owner fills Q_poly⊗b0 and the separate remaining packet has expected maximum rank by the same private/Fourier/CRT construction (independence or fullness according to count).

This is a full physical half-support theorem, not a claim for H>M/2−1, odd cores, multi-owner cells, or automatically all pure parent critical ranks. If w>M/2 its displayed support is empty. No Lean or novelty-priority claim.
