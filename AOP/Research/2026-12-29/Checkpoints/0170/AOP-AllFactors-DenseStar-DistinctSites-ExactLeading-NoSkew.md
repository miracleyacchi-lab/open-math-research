# Arbitrary dense-star distinct-site leading rank: remove every skew kernel

Status: proposed mathematical theorem, independent audit requested. This is a different genuine specialization from the common-site star. It proves exact leading rank with only the j actual radial directions remaining, for arbitrary dense offset j=c−1 in an explicit large-size regime. It does not yet prove those radial repairs or full tangent rank.

## 1. Setup and actual simultaneous separate-site Q_i,C_i genericity

Let chosen axis c=j+1,j≥2, other Segre Y with L projective chart coordinates, ambient M, largest original projective block h, and γ≥0 common pure-direction fibers. Group t generic actual marks U_i in each of c basis slices, i=0,...,j. Write
q=M−γ−t(L+c)−j, r=q+j=L−k,
R=cq−jL=L−(j+1)k−j(j+1)≥0.
Keep the original grouped span A_i of its t tangents plus common γ and all other grouped pure lines, exact codim r. Assume R≤100j² (substantial-room common-site theorem covers larger rooms), L≥10000c⁴, h≤L/(100c), M≥(L+c)^6, t≥j e3, and at least 7 ceil(log2 j) nontrivial other original factor blocks. These are broad explicit sufficient gates, not universal. They imply k≥L/(2c), h≤k, r≥j, r≤L. The actual previous one-extra/BC independent-tangent size hypotheses also hold. 

Choose j distinct actual old marks u_1,...,u_j in U0. The E3 osculating spaces at them (order≤3 chart Taylor coefficient spans) have direct sum for generic such marks: at a coordinate witness use binary strings of length ceil(log2 j), repeat each bit in seven distinct other factors (using two coordinate choices per factor), and fill unused factors with coordinate0. Any two anchors have Hamming distance≥7. Their coordinate order≤3 osculating spans consist of distinct radius-three Hamming balls, so are disjoint. The union injection rank is an open condition, hence valid for generic actual anchors.

Fix these anchors and their total fixed osculating span of dimension j e3. The previously audited fixed-subspace stationary span lemma gives avoidance by the remaining t−j generic tangent points: the stationary gap g−t≥M/(L+1)−M/(L+c)≥M/[(L+1)(L+c)]>(L+c)^4 (since M≥(L+c)^6 and L+1<L+c), whereas j e3<(L+c)^4. The j old anchor tangents lie inside their respective disjoint E3's; thus quotienting by the grouped U0 tangent span preserves the direct sum of E3(u_i)/T_{u_i}. Add γ generic common simple lines also modulo this fixed union, with sufficient slack (c−1)t+r≥j(e3−L−1), from t≥j e3. This is the same fixed-subspace stationary/simple-line injection as the earlier one-site cubic proof, now for one actual direct sum subspace.

Vary the (c−1)t actual other grouped marks as simple lines in the quotient by that fixed own tangent/common span. At each such variable mark p the actual tangent T_p fills the current final quotient A0 (replace its simple line by tangent, t+1 generic tangents with all remaining simple lines, r≤L). Hence the actual Grassmann span-map differential is onto (each moving simple mark gives its independent projected line component). The resulting real annihilator r-plane is general, and its restriction to the injected direct sum of all E3(u_i)/T_{u_i} is general there. Choosing row bases, this gives genuinely jointly general r-tuples (Q_i,C_i) of mixed quadratic/cubic coefficient forms at all j sites, jointly over the product of their allowed coefficient spaces. In particular the Q_i coefficient tuples are mutually general independently, not a single common Q at all sites. The restriction map to the direct sum allows each row's coefficients in all components arbitrarily in a dense open, since target row rank r and each jet space is larger than r. All actual other-slice jets may correlate arbitrarily with these Q_i,C_i.

For every linear slice i≥1 and old anchor u_l, the true distinct first jet B_i^{(l)}:V_chart→C^r is surjective: u_l is included as a simple line in A_i and replacing it by an actual tangent again gives expected full rank since r≤L. All these finitely many actual opens are simultaneous. Take K_i=ker B_i^{(i)}, choose any actual linear right inverse s_i, and put A_{il}=s_i B_i^{(l)} for l≠i, rank r. Coordinate charts at the different u_l have common symbols for their L mixed-block chart variables; no physical identification of the actual points is assumed beyond these coordinate evaluations. 

## 2. Uniform shifted rank lemma for two independent mixed row systems

Use the already proved MixedSpan lemma from MixedPolar-UniformLowRankSpans: for a independent test directions x_h and arbitrary z-plane Z, the sum of mixed monomial polar image spaces mixed(x_h⊙Z) has dimension≥a(z−h)−binom(a,2), uniformly. The h in this formula denotes largest original block size, not the test index.

Let Q,Q' be jointly generally chosen r-tuples of mixed quadratic forms. For arbitrary rank-r linear A:V→V and arbitrary fixed linear row matrix T:V→C^r, consider
D_ρ(A,T) = {x∈V : there exists y∈V with rank[H_Q(y)+H_{Q'}(x) A+T]≤ρ},
where H_Q(y):V→C^r denotes polar derivative, 0≤ρ<r,d=r−ρ. Assume
d[a(r−h)−binom(a,2)] > 2L²+2aL+a dρ.        (PairSpanGate)
Then for generic Q,Q', uniformly for all A,T, the linear span of D_ρ(A,T) has dimension <a.

Proof: if there are a independent x_l in such a set, choose witnesses y_l and d-dimensional coefficient-annihilator planes Λ_l. Fix Q,A,T,x_l,y_l,Λ_l. Restrict each relation to a right inverse of A onto Z=im A. They require that on the mixed evaluation subspace mixed(x_l⊙Z), Q'(vectors) have their Λ_l evaluations equal to prescribed affine values (determined by the fixed Q,y_l,T and chosen linear preimages). Choosing independent successive subspaces of these evaluations costs in Q' coefficient parameters at least d times the sum span dimension, hence ≥d[a(r−h)−binom(a,2)]. If affine prescriptions are inconsistent this bad incidence is empty, only stronger. The independent Q_i rows here are essential: Q was fixed, so Q' coefficients genuinely free. Vary both A,T (≤L²+rL≤2L² parameters), all x_l,y_l (≤2aL), and Λ_l (a dρ), while leaving Q unrestricted as a base parameter. Rank/fiber equations are constructible in finite charts. PairSpanGate makes the bad projection proper over generic paired Q,Q', uniformly **every** A,T. This does not depend on actual independence of A,T from the source quadrics.

Corollary: fix such generic Q,Q', any A rank r, and a family of T of dimension p−1 (e.g. a linear combination of p−1 fixed matrices). The union over T of D_ρ(A,T) has dimension ≤(a−1)+(p−1), by fiber dimension, since the linear-span bound holds for each T. Thus generic x avoids all those low-rank possibilities for every y and every family coefficient, provided a+p−2<L. This remains uniform for any fixed A and other family matrices.

## 3. Actual directed cross leading column spaces

Take the genuinely shared extra point i with chosen-axis vector e0+e_i and pure chart path approaching its OWN distinct old site u_i in velocity v_i. For ε≠0 its axis variations add its projected value line to every slice. Normalize quadratic slice0 by ε² and all other slices by ε. At leading order these j values in slice0 are Q_l(v_l) and in linear slice i are B_i^{(l)}v_l. Each linear family is jointly independent at generic velocities because every B_i^{(l)} is onto and the v_l vary independently; finitely many opens intersect. The quadratic values' independence will follow from the full column result below (also each separately general Q_l). At active slice i the leading direction constraints preserving those value lines require
δ_i ∈ K_i+span(v_i,A_{il}v_l:l≠i)
as actual vectors (the own s_i B_i^{(i)}v_i differs from v_i by K_i). These directions have dimension k+j on the linear value-good open. In slice0 their images are the list
H_{Q_i}(v_i)K_i for each i;
H_{Q_i}(v_i)A_{il}v_l for each ordered pair i≠l;
Q_i(v_i) for each i (own radials, irrelevant factor 2).
There are jk+j² columns, and importantly the different Q_i prevent the universal same-site skew cancellation. We prove the entire list independent; in particular no claim that cross columns are independent without the following argument.

## 4. Fixed-previous tuple induction: exact leading independence, all fixed-moving rank-drop codim≥2

For an initial subset of u sites, p=u−1,j≥u≥1, suppose all columns of §3 involving only the p preceding velocities are independent at generic tuples. Their fixed span F has dimension F_dim=p k+p². For moving w=v_u, the remaining columns modulo F are:
- k+p linear columns from H_{Q_u}(w)Y, with Y=K_u+span(A_{ui}v_i:i<u), dimension k+p at generic previous velocities (A_{ui}=s_u B_u^{(i)}; all original linear value images independent);
- p additional linear maps H_{Q_i}(v_i)A_{iu}w, one for each previous site;
- one quadratic Q_u(w).
Any relation is exactly
H_{Q_u}(w)y + Σ_{i<u} e_i H_{Q_i}(v_i)A_{iu}w + b Q_u(w) ∈ F,
with y∈Y.
The scalar rank of every nonzero H_{Q_u}(x) is at least ρ0=jk+j²=r−j−R by the same uniform polar support-strata proof in the arbitrary dense-star common-site leading note, allowing R=0. All affine fibers of Q_u have dimension≤k since h≤k; the same upper bound holds for ANY affine-linear shift of Q_u, by projective closure at infinity: its positive-dimensional fiber component has a nonempty hyperplane-at-infinity section lying in the projectivized homogeneous zero fiber of Q_u, dimension≤k−1. Thus a fiber component dimension≤k. This does not require the linear shift to be a polar of the same Q.

If b≠0, normalize b=1. For fixed relation parameters y,e, the equation that this quadratic-plus-arbitrary-linear map takes values in F has solutions dim≤k+F_dim by its all-fiber bound. Varying y,e costs k+2p. Total dim≤k+p k+p²+k+2p≤(j+1)k+j²−1=L−(R+j+1), so bad codim≥R+j+1. This covers even the distinct-site incoming linear shifts, without an invalid completing-square assumption.

If b=0, all e_i=0, projectivize nonzero y, parameters ≤k+p−1; uniform raw polar rank ρ0 and quotient by F imply bad codim at least ρ0−F_dim−(k+p−1)≥j+1. 

If b=0 and some e_l≠0, normalize that one to 1. For fixed preceding other velocities and remaining e_i, write the linear matrix as N(y)=H_{Q_u}(y)+H_{Q_l}(v_l)A_{lu}+T where T is the sum from other i, a family of dimension ≤p−1. Set ρ=F_dim+p+3. For every u≤j with p≥1, d=r−ρ≥k. PairSpanGate holds uniformly: choose a=32c², use k≥L/(2c), h≤L/(100c) and r−h−ρ=d−h≥L/(3c). Then
a d(r−h−ρ)−d binom(a,2) ≥32c²*(L/(2c))*(L/(3c))−L*(512c⁴) > 5 L² > 2L²+2aL
at L≥10000c⁴. Also a+p−2<L and ρ<r. By §2 corollary, for generic v_l and every y, all remaining e coefficients, rank N(y)>ρ. This is simultaneous on generic actual preceding tuples for every possible normalized index l, since the other velocities fixed were arbitrary and the fiber avoidance is proper, and our lemma uniform all actual A and family T matrices regardless of correlation with the independent Q_u,Q_l. For p=0 this case is empty.

For each fixed normalized e tuple (and fixed actual preceding generic velocities), the locus in y with rank N(y)≤ρ0−1 is finite: the homogenized minors at infinity in the affine y-linear system are those of H_{Q_u}(y), and uniform rank≥ρ0 for every nonzero y leaves no infinity point of such a locus. Any positive-dimensional affine algebraic component would meet projective infinity, contradiction. This argument is valid for y restricted to its actual linear plane Y as well. Thus the exceptional locus in normalized (e,y) parameter space has dimension≤p−1 (finite y fibers), while there the raw rank>ρ gives rank modulo F≥p+4. Its w bad codim≥(p+4)−(p−1)=5.

On the remaining y,e locus raw rank≥ρ0, hence quotient rank≥ρ0−F_dim. Parameter dimension ≤k+2p−1. Bad codim≥
ρ0−F_dim−(k+2p−1)
=(j−p−1)k+j²−(p+1)²+2 ≥ 2.
All three relation classes thus give rank-drop locus codim≥2 for generic fixed preceding actual velocities. This statement is uniform in the coefficient planes and actual A,K correlations as above. For u=1 it also holds from the simpler quadratic and polar cases. In particular the new block columns are independent at generic moving w, and finite induction proves full independence of the complete jk+j² list.

## 5. Actual leading rank and exact remaining obligations

With the independent column list and value families above, the simultaneous leading direction kernel after quotienting all j true added value lines in each slice is exactly the j own radial lines. Indeed the active linear slices each have surj map B_i^{(i)} modulo the j value lines, independently across i. Their common-preserving direction domain is the dimension j(k+j) list above, which maps injectively into the quadratic output before taking its j independent pure Q_l(v_l) lines. After that quotient, its kernel has dimension exactly j, spanned by the genuine own δ_i=v_i radials (no other leading relation, in particular no pair rotation). Thus the normalized directional rank is jL−j rather than jL−binom(j+1,2). The actual nonzero ε product chart deformation yields expected tangent rank minus at most j, by its nonzero leading minor; this uses the j independent actual extra axis variations in every slice.

The actual j higher-order radial columns still need to be shown independent modulo this new leading span. Their genuine formulas are R_i(v_i)=C_i(v_i)−H_{Q_i}(v_i)s_i H_i^{(i)}(v_i), using the *own distinct-site* cubic and its active slice's quadratic coefficient. C_i tuples are genuinely jointly general as in §1, but these other coefficients may correlate. The fixed-moving rank-drop proof in §4 was for the preceding LEADING columns only, not arbitrary added previous radial constants; no general independence after those additions is implied. This is an exact general-j leading solution, not a full tangent/rank theorem or claim of all dense-star states.