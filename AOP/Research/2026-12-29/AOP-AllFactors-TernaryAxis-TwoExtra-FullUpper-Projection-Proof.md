# Full ternary two-extra upper range via near-room radial repairs and algebraic projection

Status: new mathematical proof, independent audit requested. It treats the superabundant side j=2 using actual leading/radial columns. The nearest negative rooms R0=−1,−2,−3 suffice, and all deeper negative rooms follow by algebraic output augmentation and projection, not by pretending the larger jets are actual. Combined with separately proved mixed perfect and lower j2 theorems, it covers every ternary two-extra remainder in the stated many-factor size region.

## 1. Setting and abstract true-jet reduction

Take c=3, other Segre L,M,h, common pure-direction γ, t≥e3, M≥(L+2)^5, h≤L/32, L≥300, at least 9 nontrivial other factors. Let q=M−γ−t(L+3)−2≥0, r=q+2, R=3q−2L<0. Desired rank s=3t+2 is superabundant. (If q=0, the two independent value lines fill each r=2 quotient directly; the argument also permits that case.) As before grouped t actual marks per slice give codim r= M−γ−t(L+3) (positive). At common u∈U_0, actual joint Q,C of r mixed quadrics/cubics are genuinely general, B2,B3 surjective: this uses the same stationary/osculating and actual Grassmann arguments, r≤L for L≥300 and R<0. The actual linear-block quadratic jets H2,H3 may correlate arbitrarily. Let K_i=ker B_i, and E(v,w)=H_Q(v)K2 + H_Q(w)K3 + span(Q(v),P_Q(v,w),Q(w)). Corrected actual radial columns are R2(v)=C(v)−H_Q(v)s2 H2(v), R3(w)=C(w)−H_Q(w)s3 H3(w).

In the genuine common-site normalization (two added actual e0+e2,e0+e3 points), all three slices have two independent true normalized value lines. The active linear-block quotient outputs of dimension q each are independently filled by the two points' leading directions because B_i onto. The kernel of those linear-block maps has remaining first-block image E modulo the Q value lines. True normalized radial derivatives add R_i modulo E after canceling their linear components. Therefore proving E alone, or E+the corrected radial columns, spans the full C^r is sufficient for actual full upper rank. This sufficiency needs no assertion of independence of all leading velocity columns; for spanning, selecting any full independent minor is enough.

We first prove the abstract spanning assertion for the nearest negative integer room R0∈{−3,−2,−1} compatible with L modulo 3. The proof is uniform in arbitrary K-planes and arbitrary quadratic correction data, using only generally chosen Q,C. Then it will project down to the actual smaller-r geometry.

## 2. Uniform polar estimate at nearest negative rooms

For now let R=R0 in {−3,−2,−1}. Write k=L−r, so 3k=L−R−6 and r−2k=R+6. Let f=max(k,h). Generic Q has all affine fibers dimension≤f by the fixed mixed-coordinate base plus projective infinity. We have f+2k≤L−R−6: if h≤k equality, otherwise ≤3h≤3L/32 (an even stronger bound).

A generic r-tuple Q uniformly satisfies
rank dQ_x ≥ 2k+R+4  for every nonzero x.
Indeed rank≤2k+R+3 has determinantal first codimension factor r−(2k+R+3)=3. The second factor e(x)−(2k+R+3), with mixed monomial derivative ranks e=L,L−1,L−n_i on support≥3,2,1 respectively, gives total codimensions L−R+3, L−R, and L−R+3−3n_i. These strictly exceed their respective projective stratum dimensions L−1,2h−1,h−1. Hence all bad incidence projections are proper. Generic x has full row rank r, also.

The complete-square polar-relation proof (Uniform-LeadingRank) now gives full independence of all columns of E at generic v,w (dim 2k+3). For a nonzero scalar symmetric quadratic coefficient tuple its projective relation incidence dimension is at most L+f+2k+2≤2L−R−4≤2L−1. For the all-linear case uniform rank above gives dimension≤2L−(2k+R+4)+(2k−1)=2L−R−5. Thus all relation parameters vanish at generic v,w. More quantitatively the pair rank-drop δ≥1 strata have dimension≤2L−R−δ−3, from subtracting their projective kernel fiber dim δ−1. For generic fixed one velocity, the other rank-drop δ strata have dimension≤L−R−δ−3.

At R=−3 we have r=2k+3 exactly, so E spans the full output. This is immediate actual upper fill, with no cubic correction needed.

## 3. First true radial supplies the last unit at R=−2 and one unit at R=−1

At R=−2 or−1, F_v=H_Q(v)K2+C Q(v) has dim k+1 generically. Bad F_v rank incidence with nonzero coefficient of Q(v), via complete square, has dimension≤f+k≤r−R−6; the all-linear case has dimension≤L−(2k+R+4)+k−1=r−R−5. Both are strictly less than r−1.

For generic fixed v the intersection of E(v,w) over generic good w is exactly F_v by the original OneRadial-MixedJet height argument, with revised bad-stratum bound: an annihilator in G_v=F_v^⊥ imposes k+2 homogeneous equations on w and thus affine solution dimension≥L−k−2. Over good w the annihilator projective fiber dimension is r−2k−4=R+2≥0. Over bad rank-drop δ its dimension grows by δ, while the rank-drop base dimension≤L−R−δ−3. Thus bad incidence dimension≤D0−(R+3), where D0=L+r−2k−4 is the generic incidence dimension. Here R+3≥1, so it is strictly smaller. The height bound forces annihilators from every generic good open in w to span G_v, proving the intersection.

The established genuine corank-one critical cubic pairing argument of OneRadial (at least 4/5 other blocks, L large) gives a critical affine locus dimension r−1 with H_λ v=0,dQ_v rank r−1, λC(v)≠0. The bad F_v locus above has strictly smaller dimension, so the critical vector can be chosen in F_v-rank-good open. Therefore R2(v) cannot generically be in F_v: if it were, it specializes there and λ would give λC(v)=0. By the exact intersection, R2(v) is outside E(v,w) at generic pairs. This is the same genuine normalized radial formula, no new correction construction.

At R=−2, dim E+CR2=2k+4=r, hence the abstract spanning assertion and actual upper fill follow.

## 4. Second radial at R=−1 by the reflexive C_0 gate

At R=−1 we have r=2k+5. Fix generic w such that F_w=H_Q(w)K3+C Q(w) has dim k+1, w∉K2, dQ_w rank≥2k+4. In quotient by F_w the remaining k+1 linear and one quadratic columns (in moving v) have rank-drop codim≥3: the relation with nonzero quadratic coefficient has dimension≤f+2k+2≤L−3 as above. For the all-linear relation vector x=k2+a w, split high rank≥2k+4, where polar rank modulo F_w≥k+3 and projective params k give incidence≤L−3; versus low rank≤2k+3 (uniform rank exactly at least that). The low parameter set is proper closed since w itself high-rank, so projective dim≤k−1, while rank modulo F_w≥k+2. This also gives incidence≤L−3. Thus this graded linear/quadratic cokernel is reflexive for every such fixed w, arbitrary correlated K's.

Apply exactly coefficient gate C_0 from Reflexive-Module-RoomOne at m_0=r−k−1 (no augmented fixed radial). It excludes divisorial zeros of the first corrected radial R2(v) on E-good open, uniformly in actual correlated H2,s2 data. Its proof needs only the codim≥3 just established, not positive room. The gate holds in the stated h≤L/32,L≥300 package: H3dim≥L³/8, m_0≥L/3, RHS of C_0 bounded by (11/6)L³+(11/3)L²+3L as before, strictly below m_0 H3dim≥L⁴/24. Hence no extra arithmetic restriction.

The expanded annihilator intersection of TwoRadial-Divisor now applies with exact revised dimensions. For fixed generic w, annihilator of E(v,w)+C R2(v) inside G_w=F_w^⊥ imposes k+3 homogeneous equations in v; each fixed ℓ solution dimension≥L−k−3. Over good v projective annihilator fiber dimension r−2k−5=0. Over E rank-drop δ, base dimension≤L−δ−2 and fiber grows by at most δ+1, so bad incidence dimension ≤D1−1 with D1=L+r−2k−5=L. Over E-good radial failure, base codim≥2 from C_0 and fiber grows one, again ≤D1−1. The height argument therefore gives generic-v intersection exactly F_w. The same corank-one radial pairing excludes R3(w)∈F_w generically. Hence by this intersection the two radials are independent modulo E at generic pairs. Their span with E has dimension 2k+5=r. This proves upper fill at the R=−1 boundary.

These proofs also establish the required abstract statements for ANY general r0-tuple Q,C and arbitrary K2,K3 and correction maps s_i,H_i with their given dimensions, not only for actual Segre grouped quotient data. This uniformity enables the next reduction.

## 5. Algebraic augmentation and projection covers all deeper negative rooms, including pure

Fix the actual q,r with R<0 as in §1, and choose the largest integer q0 with 3q0−2L<0. Thus R0∈{−3,−2,−1}, q≤q0, r0=q0+2≤L. If r=r0, use §§2–4. Otherwise extend the genuine Q,C tuple of r output rows to a generally chosen tuple (Q̃,C̃) of r0 rows with the first r rows unchanged. Such a generic extension exists for a generic smaller tuple: coordinate projection of the nonempty open of good larger tuples contains a dense open of smaller tuples; equivalently a generic fiber meets the good open. Genuine joint genericity in §1 permits this choice. No assertion that the added output rows come from any actual grouped configuration is made.

Extend each actual surjective B_i to an arbitrary surjection B̃_i:W_chart→C^{r0} with first r coordinates B_i, so K̃_i⊂K_i; this is possible since r0≤L. Also extend its quadratic tuple H_i to H̃_i having first r rows actual. Choose arbitrary right inverse s̃_i of B̃_i. Then
B_i(s̃_i H̃_i)=H_i,
so s̃_i H̃_i−s_i H_i takes values in K_i. Hence the projected auxiliary corrected radial R̃_i differs from the genuine corrected R_i only by a vector of the form H_Q(v_i)k_i, k_i∈K_i, already contained in the actual E. Similarly every projected auxiliary leading column lies in the actual E, because K̃_i⊂K_i and the first r components of Q̃ are Q.

Apply the uniform abstract boundary statement to Q̃,C̃ and these arbitrary extended correction choices. At generic velocities Ẽ together with the required zero/one/two auxiliary radials spans C^{r0}. Project to its first r coordinates. The projected spanning set belongs to actual E+span(R2,R3), so that actual span is C^r. This is an open condition in velocities; intersect with the nonempty actual normalized value-line and grouped rank opens. Then the genuine leading/radial tangent rank argument of §1 fills the actual upper configuration. This completes every q≥0 with R<0, including γ=0, without any invented actual higher rows or separate q case enumeration.

This upper theorem is under the stated many-factor size gates. It does not prove all full-format ranks unless the neighboring lower residue is separately closed, nor arbitrary c≥4 multi-extra upper ranks. It is an exact standalone upper terminal for ternary axis with two added shared marks.
