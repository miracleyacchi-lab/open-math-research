# One-base actual H-dependent literal rows via Rado on the global moment kernel

30 December 2026 JST. New denominator-unbounded interval below λ=2, where common literal pure-row containment is structurally insufficient. This proof makes the actual scalar E support vary per physical high target/label, then employs independent representatives on an exactly controlled GLOBAL moment kernel. It retains all literal rows, not only the old residual quotient. No arbitrary global E matrices and no unproved shared per-pool rank assumptions.

## 1. Exact finite theorem

Retain a≥2n,n≥3,b,c,r=bn+h with 0<h<b,z=b−h,d=a−n−2,A=d+2,K=A c−r,w=c−K,c=2K+f,K>0,f≥0. Set
    E=K−n(a−2)>0, F=(n+1)(a−2), Q=w+F,
    z0=z−h, T=w−E, D=z0 E−h T = zE−h w.
Choose integer 3≤p≤n and L=p+1 distinct poles. Require
    pK≤A f,
    0<z0<h, 0<T<E, D≥0,
    E−T≥F,
    m0=ceil(D/(E−T)) < z0,
    (h−m0)²+(z0−m0)² ≤ p(h−m0)(z0−m0),
    E²+T²≤pET.
If D=0, m0=0 as usual. Then generic true tangent rank at literal r is min(abc,r(a+b+c−2)).

Use the independently checked joint paired-polynomial scalar X/pole realization, true cyclic low routing and literal+necessary high moment limit from `AOP-2-PairedPolynomial-ActualGlobal-LiteralWidthThree-Rank-And-ContinuousSlopeInterval.md` §§2–3,6. Use exact typed rational pole signatures from `AOP-2-PairedPolynomial-TypedBaseRationalPoleBasis-UnboundedDonorRatio.md` with k=1 and p residual channels. Use the exact general width-p theorem from source `AOP-2-PairedPolynomial-LiteralGrassmann-AllPoleCounts-ContinuousIntervals.md` §1: proved primary Proposition3.18 of Gesmundo–Lysikov–Steffan arXiv:2212.09794, consuming entire pinned later width-three cone theorem. No literal Grassmann inclusion or pure-row structured witness required.

## 2. Actual one-base high quotient separating moment and ALL literal rows

Use same special scalar X support on low coordinates U_1,...,U_n (a−2 each), true cyclic low routing, so every limiting low source coefficient ranges over the SAME coordinate complement R dim E. Unlike prior coalescent high witness, do NOT prescribe a common high V_p support; high physical scalar X will vary independently by target H and position p0. Coalesce all base sources to product P(t), and all z0 residual sources to P_*(t)=P(t)+ε t, both monic degree n with disjoint simple roots (P(0)≠0, generic ε≠0); high target nodes converge by position to s_1,...,s_{n+1}, monic H(t) with disjoint simple roots. The four-or-more rational signatures
    1/(P H), t^u/(P_* H) for u=0,...,p−1
are linearly independent (private base root then numerator independence). Choose exactly L=p+1 distinct poles with invertible evaluation matrix as prior; audited raw paired-poly pole maps jointly arbitrary under pK≤A f. Therefore one independent effective base map M_b:R→C^w and p independent residual maps M_u:R→C^w are available. Left base each of h donors chooses constant actual N=1 into its own target, zero elsewhere. Residual left coefficients B_u∈Mat(h,z0) arbitrary, actual N(t)=Σ_u B_u(H,j)t^u of degree≤p−1≤n−1. All these true perturbations coexist with cyclic low→low pairs.

Choose the effective base M_b INJECTIVE, as the coordinate inclusion R→C^w=R⊕C^T (w=E+T). At high target H its actual literal base polynomial map L_b,H:R→literal_F may depend on all its X rows. The base combined map G↦(G,0,L_b,H(G)) is injective regardless of that literal map; independent h copies consume hE.

Its quotient is exactly C^T⊕literal_F by the surjection
    (m_inside,m_outside,L) ↦ (m_outside,L−L_b,H(m_inside)).
This quotient identification legitimately varies with H; the moment factor C^T is common. For residual channel u write its independently arbitrary effective moment map M_u=(M_u^0:R→R, M_u^1:R→C^T). The genuine quotient map into H is
    G ↦ (M_u^1 G, L_u,H(G)−L_b,H(M_u^0 G)).
Thus we can vary the entire literal map on each H via its physical scalar rows and shared M^0_u, while all M_u^1 and B_u remain common independent moment matrices. There are precisely F literal rows per high target; we have not assumed base literal full or ignored its actual shear.

Take channel u=0 (constant polynomial N=1) with M_0^0=diag(μ_j) on the coordinates of R. For u≥1 set M_u^0=0, scale actual N coefficient B_u by η≠0 and its effective outside moment by η^-1, so effective moment product unchanged but that channel's literal rows are multiplied by η. In the rank-witness limit η→0 all literal rows therefore involve only u=0 left matrix B_0. This is a finite limit of actual free coefficient choices; independent effective raw maps may be large at tiny η but finite. A nonzero minor at limit suffices and is retained at small nonzero η.

For high position s=s_{p0}, let J_b(t)=[P(t)−P(s)]/[P(s)(t−s)] and J_*(t)=[P_*(t)−P_*(s)]/[P_*(s)(t−s)]. They are degree n−1 and coprime because P_*(s)J_*−P(s)J_b=ε. The true right scalar E column at coordinate j is X_{H,p0,j} h_{j,s}(t), where h=[(t−λ_j)^{d+1}−(s−λ_j)^{d+1}]/(t−s). Hence after base shear and η-limit the literal map at this label on tuple G∈C^{z0}⊗R is
    Σ_j X_{H,p0,j} h_{j,s}(t) (J_*(t)−μ_j J_b(t)) · (B_0 G)_{H,j},
with target Poly_{a−3} dimension a−2. THIS is the exact physical scalar row formula, not arbitrary row matrices.

## 3. Literal support can select any a−2 coordinate forms at one physical label

For any specified set S of a−2=d+n coordinates of R, the polynomial columns
    h_{j,s}(t)(J_*−μ_j J_b), j∈S
are generically independent in Poly_{d+n−1}. Proof: split S into d+1 and g=n−1 entries. On first group choose μ_j=0; h_j coefficients form a Vandermonde basis of Poly_d at distinct generic λ_j, giving J_* Poly_d. On last group let μ_j tend to infinity and divide those columns by μ_j; limit is −J_b h_j. Since J_*,J_b coprime degree g and d≥g−1, their two multiplication images span full Poly_{d+g}; the induced map Poly_d→Poly_{d+g}/J_*Poly_d via J_b is therefore onto the g-dimensional quotient. The family of h_{λ,s} as λ varies spans Poly_d (same Vandermonde coefficient argument), so choose g distinct λ_j with independent images in that quotient (greedy, generic λ avoids finite excluded values). This yields a nonzero determinant at the scaled limit, hence finite μ_j rank-open. For every S and every s_{p0} this is a nonempty polynomial open in the SAME (λ_j,μ_j) variables. Finite intersection ensures a single generic choice works for ALL target positions and all support sets. It is independent of the moment matrices.

Choose each actual high scalar row X supported on exactly an arbitrary S of a−2 coordinates, entries1 there, zero elsewhere. Its a−2 literal rows, by above invertible coefficient matrix, then span exactly
    ℓ_H ⊗ span{e_j^*:j∈S},   ℓ_H = row H of B_0.
Different labels may choose different S, including across targets and across positions of the same target. This uses actual scalar E support only; the eventual rank witness will release these special support choices. We may choose S after deciding which coordinate rows are independent on the actual moment kernel.

## 4. Exact generic moment kernel and Hall projection bounds

On residual source C^{z0}⊗R and target C^h⊗C^T, the moment operator in the η-limit (indeed for all η after inverse scaling) is
    M=Σ_{u=0}^{p−1} B_u⊗M_u^1.
The two matrix tuples are independently arbitrary. Ratios h/z0>1 and E/T>1 are in width-p cone by the finite assumptions (left ratio (h−t)/(z0−t) increases with t if h>z0, so t=0 follows from t=m0). The exact width-p theorem (exchange Kronecker factors to sorted pair (T,E),(z0,h)) gives rank hT because D=z0E−hT≥0. Hence on a nonempty open the true kernel K0=ker M has dimension D. Also B_0 has any ≤z0 rows independent (generic fullspark). All this is in the common actual coefficient witness space.

For any set A0 of t physical high targets, define K_A = K0∩(ker{ℓ_H:H∈A0}⊗R). The rank on K0 of the union of all scalar-coordinate candidate rows ℓ_H⊗e_j^* from these targets equals D−dim K_A. For t≥z0, the left forms span source dual, K_A=0. For 0≤t≤m0<z0, write S_A=ker{ℓ_H}, dim z0−t. On this source subspace REMOVE moment target output rows H∈A0 (remove their entire C^T output). The remaining B_u restrictions to S_A, outside these H, are generic arbitrary (fix the full-rank selected B_0 rows determining S_A; all other rows in B_0,B_u independent and restriction to S_A is onto). M_u^1 arbitrary as before. Thus this reduced moment operator has generic rank
    min((z0−t)E,(h−t)T)
by the same exact width-p theorem: both opposite ratios satisfy cone, since (h−t)/(z0−t)≤(h−m0)/(z0−m0). This gives a nonempty rank-open on the actual joint B/M coefficient tuple with selected B_0 rows full rank; different A0 witness choices all meet by finite intersection. The restricted operator's kernel contains K_A (we discarded constraints), so
    dim K_A ≤ max(0,(z0−t)E−(h−t)T)=max(0,D−t(E−T)).
Hence rank of candidate union ≥min(D,t(E−T))≥min(D,t F). If t>m0 and t<z0, select any m0 subset (rank already D by m0 definition; when m0=0,D=0 trivial); monotonicity gives rank D for entire set. Thus the rank bound min(D,tF) holds for EVERY subset of high targets in one common generic moment tuple. No separate independent arbitrary row spaces for each target; all projected ranks computed from same actual M by rank-open intersection.

## 5. Independent representatives and physical completion

Choose quotas f_H∈[0,F] integers summing min(D,hF). Candidate vectors for H are the restrictions to K0 of ℓ_H⊗e_j^*, j=1,...,E. Make f_H identical slots with this set. For any subfamily of slots, supported on t targets, its candidate union rank is at least min(D,tF), which is at least the number of slots in that subfamily (≤total quota≤D and ≤tF). Thus the vector form of Rado/Hall gives independent representatives. For completeness elementary proof: induct on number of slots. If a proper nonempty subset is tight (span of its candidates has dimension exactly its slot count), choose independent reps there by induction and pass the remaining slots to quotient by their span; Hall bound holds for quotient by applying original bound to union of tight subset and any remaining subfamily. If no proper nonempty subset tight, choose any nonzero candidate for one slot and quotient by its line; for every remaining nonempty subfamily original rank ≥slot count+1 (proper), so quotient rank ≥count. Induct, base empty/one slot clear. This proves full matched independent representatives without numerical candidate scan.

At each target H the chosen f_H independent vectors correspond to distinct coordinate indices j within H (repeating same vector could not be independent). Partition them into n+1 groups of size≤a−2, one for each physical high position p0; possible since F=(n+1)(a−2). Pad each to exactly a−2 DISTINCT row coordinates (possible E≥F by E−T≥F), padding may reuse coordinates across different position groups. Choose its true scalar X support S accordingly and set entries1. By §3 the literal row span of each position contains the selected corresponding vectors. Thus actual literal map on moment kernel K0 has rank ≥min(D,hF), exactly maximum. Every high target's physical scalar X independently allowed and uses only R support, leaving low common coordinate reserve untouched. We have not prescribed separate literal coefficients inconsistent with tied E_i.

The residual combined moment+literal rank is consequently
    h T + min(D,hF)=min(z0 E,h(T+F)).
Add base hE independent images: total rank min(zE,hQ). This holds at the exact coalescent abstract high witness and η-limit, with actual literal polynomial formula; take nonzero η small, move all coalescent nodes to distinct, intersect true low rank opens, and release scalar X support specialization to realize it in audited physical paired-poly joint X/pole incidence under pK≤A f. This is the same combined limiting conormal argument as parent §6, so actual tangent rank is expected; zE−hQ=abc−r(a+b+c−2). No use of arbitrary common high literal row Grassmannian, and lower/upper both proved.

## 6. Uniform continuous interval below two

For fixed a≥2n≥6,n≥3, 3≤p≤n, let β_p=(p+sqrt(p²−4))/2. Fix any compact interval J in
    (1 + max(1/β_p, p/A), 2),  A=a−n.
For sufficiently large integer b,c with λ(b,c)=(1−α)/α∈J, α=a c/(b+c)−n, both actual critical r satisfy finite theorem. Same arithmetic: h/b→α=1/(1+λ), K/c→α, E grows linear b, z0/h→λ−1=θ, T/E→θ uniformly. θ>p/A gives strict pole stack pK≤A f, and θ>1/β_p gives both cone ratios (strict). θ<1 gives E−T linear b and ≥F eventually.

D=zE−h w = hF+Δ, where Δ=abc−r(a+b+c−2), |Δ|<a+b+c−2 for critical integer r. Thus D=O(b) and nonnegative eventually uniformly: h/b→α≥1/3 while F=(n+1)(a−2)≥16, so hF/b≥16/3 asymptotically. Meanwhile c/b→(n+α)/(a−n−α)≤(a+1)/(a−1)≤7/5 (a≥2n≥6, α<1/2), so |Δ|/b≤1+7/5+o(1)<16/3. Therefore m0=ceil(D/(E−T)) bounded uniformly by constant depending only a,n,J, and z0 grows, m0<z0; the reduced left cone at t=m0 has same strict asymptotic margin. All finite gates hold. Both floor+ceil and all ranks follow, no rational congruence.

For p=3 this covers λ∈(1+max((3−sqrt5)/2,3/(a−n)),2); when A≥8, lower endpoint equals 1+(3−sqrt5)/2≈1.382. Choosing larger p≤n can improve towards λ≈1+1/sqrt(A) whenever n permits (exact finite interval formula, not blanket asymptotic claim). Widths uniformly large on compact intervals, no fixed denominator. This covers actual new central fractional-density region λ<2 without requiring common high literal rows. λ near1 outside the displayed gate and seam λ=2 not claimed by this source.