# Arbitrary dense distinct-site upper rank by exact-square unequal-row augmentation

Status: proposed mathematical theorem, independent audit requested. Depends on the distinct-site exact leading and ThreeConormal all-radial proofs. It extends genuine upper/perfect states for arbitrary dense offset j=c−1 under the broad large-many-factor gates. Uses no skew repair and no conjectural projection of rank from a deficient augmented matrix. Other offsets remain separate.

## 1. Original actual upper state and exact-square augmented sizes

Let c=j+1,j≥2. Keep the genuine grouped t marks per chosen-axis slice and γ common pure directions, with q=M−γ−t(L+c)−j≥0 and original row size r=q+j. Suppose R=cq−jL≤0. Impose L≥10000c⁴,h≤L/(100c²),M≥(L+c)^6,t≥j e3, with at least 7 ceil(log2 j) nontrivial original blocks, so the multiple-anchor actual coefficient proof applies. Let
q_B=floor(jL/c), δ=jL−c q_B ∈{0,...,j},
r_B=q_B+j, k=L−r_B,
r_Q=j k+j(j+1)=r_B+δ.
Then L=c k+c j−δ. The original r≤r_B≤r_Q≤L; k≥L/(2c), h≪k. The augmented quadratic slice has r_Q rows and each of the j active linear slices has r_B rows. Total augmented row count
r_Q+j r_B=jL+c j
equals exactly the number of j shared actual tangent columns (jL chart directions and cj axis value columns). The augmented leading list dimension jk+j²=r_Q−j leaves exactly j cubic radial increments for a square fill.

## 2. Actual distinct-site jets and their generic extension

Choose j distinct actual old anchors in slice0, with the genuine joint mixed Q_l,C_l row tuples of size r on their actual direct-sum E3/T osculating quotient, and all actual first jets B_i^{(l)} onto C^r. The DistinctSites-ExactLeading §1 argument applies also here because it only needs r≤L and sufficiently many grouped marks, not a lower room: separated Hamming anchors give direct E3 sum, stationary avoidance and remaining simple lines inject it, actual varying other grouped marks give onto Grassmann normal evaluation maps, thus Q_l,C_l genuinely jointly general across all sites. The actual linear first jets are onto by replacing each anchor's common pure line with tangent. All finite opens simultaneous.

Extend each site's Q_l,C_l by r_Q−r new arbitrary allowed mixed coefficient rows, and every linear slice/site first and quadratic jet B_i^{(l)},H_i^{(l)} by r_B−r new arbitrary rows. Since original Q_l,C_l jointly general on their product coefficient spaces, a generic extension yields genuinely jointly general r_Q-row tuples (projection onto original coordinates is a surjective linear map, generic original values admit a dense open of extensions in each fiber). No genericity of other linear jets relative to Q,C is needed in ThreeConormal proof; each full B_i^{(l)} can be extended to surj to C^{r_B} because r_B≤L, independently across finitely many slice/site pairs. All original row slots remain unchanged. These are abstract coefficient extensions, not claimed to be jets of new actual grouped configurations.

## 3. Verify unequal-row algebraic leading proof

Use the exact distinct-site directed leading list, with linear kernels K_i dim k (B_i^{(i)} row count r_B), right inverses and cross A_{il}=s_i B_i^{(l)} rank r_B. Source quadratic row count in every Q_l is now r_Q. The linear value families of j values are generically independent by surj; the own quadratic values will follow from leading independence as before.

The uniform generic polar bound of the original lower proof weakens by one with these unequal sizes, but still suffices. Specifically rank dQ_x≥ρ0=r_Q−j−1=jk+j²−1 for every nonzero x. For rank≤r_Q−j−2 the fixed-x determinantal codim is
(j+2)(e(x)−r_Q+j+2).
On support≥3, e=L, so second factor k−δ+j+2. Then codim=(j+2)(k−δ+j+2)>L−1 since L=(j+1)k+(j+1)j−δ and k≫j². On support2 subtract one per first factor, still >2h−1 (indeed >L−1 under our large gate). On support1 subtract n_i≤h≤L/(100c²); still strictly >h−1, easily since (j+2)k≥L−O(j²) and (j+2)h≪L. Hence the generic uniform bound holds simultaneously for all augmented Q_l. Their homogeneous zero and all affine-shift quadratic fibers have dimension≤f=max(L−r_Q,h)=k−δ by the same mixed monomial base and projective infinity arguments (k≫h+δ).

The PairSpanGate proof of DistinctSites-ExactLeading §2 holds with source r_Q rows, image Z=im A of dimension r_B, and d=r_Q−ρ. The mixed-span bound is a(r_B−h)−binom(a,2), fixed independent Q,Q' arguments unchanged, and A,T parameter dimensions ≤L²+r_Q L≤2L². Set a=32c², p≤j−1, F_dim=p k+p², ρ=F_dim+p+3 as before. Then d=r_Q−ρ≥k and r_B−h−ρ=d−δ−h≥L/(3c). Indeed k=L/c−j+δ/c ≥L/c−j and δ≤j, h≤L/(100c²). Therefore
d[a(r_B−h)−binom(a,2)]−a dρ
≥32c²*(L/(2c))*(L/(3c))−512c⁴ L > 2L²+2aL
under L≥10000c⁴. This is precisely the needed modified PairSpanGate; a+p−2<L. Thus the generic fixed previous-velocity uniform shifted-matrix rank>ρ conclusion remains valid.

Induct preceding sites exactly as before. With F_dim=p k+p², moving relation columns linear H_Q(w)Y (dim k+p), p incoming linear maps, and own Q(w):
- Nonzero quadratic scalar: fixed parameters all-fiber dim≤k−δ+F_dim, vary k+2p parameters; at worst p=j−1 gives total≤(j+1)k+j²−1−δ=L−j−1, strict.
- All incoming coeff zero: projectively vary nonzero y, uniform polar rank≥ρ0 gives positive codim, one less than before.
- Some normalized incoming coeff: exceptional rank≤ρ0−1 in y finite for each coeff by affine infinity and uniform polar bound; raw rank>ρ by modified PairSpanGate, so exceptional bad incidence codim≥5. Nonexception raw rank≥ρ0 yields codim≥ρ0−F_dim−(k+2p−1)≥1 (at p=j−1, exactly one less than previous bound 2). 
Only **generic full column rank** is needed in the distinct-site all-radial conormal proof, not the earlier codimension≥2 moving rank-strata estimate. Thus this possible one-unit codim weakening is harmless. The induction proves all jk+j² columns independent and leaves only j own radial normalized directions at the augmented square size. There are no skew leading directions.

## 4. Verify ThreeConormal exact radial repair at the new sizes

The ThreeConormal proof uses generic scalar Hessian corank≤L/(2c)+c, from the a0=2c mixed Gram differential rank strata and Grassmann corank fibre bound, for any number of source rows ≤L. This applies to the augmented r_Q-row tuples. For every λ≠0 and any actual/abstract K_l of dim k≥L/c−j, the rank of H_{Q_l,λ}|K_l≥k−corank>3 under large L. Thus for fixed moving w, varying preceding tuples of independent E+prior a radials gives combined annihilator span dimension≥3, by exactly the prior real conormal incidence argument on one other distinct site's fixed polar K_l columns. It only requires generic E+prior independence, so the modified codim≥1 leading proof suffices. A putative generic failure of next radial implies membership in three such preceding spans for all generic w, and H3 independent moving cubic evaluations impose codim 3H3 uniformly.

The full unknown auxiliary count is now
A_three≤j² r_B L + r_B H2dim + 3(j−1)L+3a r_Q,
because the active linear quadratic correction H_i has r_B rows, fixed prior radial values have r_Q outputs. The row parameters Q_l,C_l are genuinely jointly general at their augmented sizes; condition on other C_l to vary current C_i and count all B,H arbitrary. For a<j, using r_B=L−k≤L−L/(2c), r_Q≤L gives
A_three ≤ j²L² +(1/2−1/(4c))L³+6jL
while 3H3dim≥(1/2−3/(200c²))L³. Same strict gate L≥10000c⁴. Thus the identical uniform three-conormal incidence inserts every one of the j higher-order radials, with no independent assignment of the other cubic/quadratic sources and no requirement to estimate rank-drop codim after adding prior radials. The augmented square normalized derivative/value rank is full.

## 5. Exact projection to the original genuine derivative matrices, preserving all higher terms

At each actual anchor u_l and slice i, the true quotient-evaluation function in chart coordinates near u_l is an analytic r-row function f_i^{(l)}, arising from actual linear evaluation of the Segre chart. In own slice0 it vanishes to order≥2 at each old anchor, in other slices order≥1. Define an extended germ by stacking that entire original analytic function (ALL its Taylor terms) with the selected additional polynomial rows: mixed degree2/3 own slice rows Q_l,C_l, linear/mixed-degree2 rows B_i^{(l)},H_i^{(l)} other slices, higher added pieces zero. Different anchors are distinct actual points, so these germs can be defined independently on disjoint sufficiently small neighborhoods; no claim that the added rows are global linear functionals on the Segre ambient, and no consistency issue between disjoint germs. All column evaluations involve only the corresponding anchor local path.

Use actual extra axis vectors e0+e_i and actual normalized factor-chart paths approaching these distinct anchors in chosen generic velocities. Form the extended derivative/value matrix with the same cj axis-value columns and jL chart velocity/radial derivative columns. Row normalization by ε^−2 in own slice and ε^−1 in other slices, quotient of the actual extended value lines, and real radial correction operations as previously proved are identities for these vanishing-order-compatible analytic functions. The exact leading and all radial limit minors are independent from §§3–4, so the extended full square matrix has full row rank at sufficiently small actual nonzero ε. This determinant argument depends on the prescribed leading jets only, and remains valid with all original higher Taylor terms intact.

Project within each extended slice to its original first r rows. For every ε and the same actual velocities, this surjective linear row projection is EXACTLY the original actual Segre quotient derivative/value matrix, since no original evaluation function or derivative was modified. Therefore full extended row rank implies full original row rank. Together with the exact grouped base spans, the j true extra shared tangents fill the original ambient vector space. This is the desired upper/perfect rank. No inference from projecting only a truncated Taylor matrix is made.

Thus arbitrary dense offset j=c−1 has full genuine upper/perfect ranks under the stated broad gates, conditional on the independent audits of the distinct-site leading/all-radial algebraic proofs. Combined with their lower conclusions it covers all signs for this offset only; arbitrary intermediate offsets and small-many-factor regimes remain unproved.