# Unequal rounding σ=1: arbitrary actual repair row functionals by irreducible pure hyperplane section

Characteristic-zero structural theorem beyond single-edge matching. Solves an actual nonperfect/deep balanced class without coordinate-packet width. Independent audit requested. Uses one low coker dimension (σ=1) and high occupancy k≥S−1, with explicit irreducible-hyperplane linear-system gate. Does NOT infer general σ or a=1 dual.

## 1. Pure hyperplane section lemma and irreducibility gate

V=⊗ actual vector factors of dims a_i≥2, N=product, base Segre chart S=Σ(a_i−1). Every nonzero linear form f on V restricts to a nonzero multihomogeneous polynomial of degree (1,...,1) in factor vectors (pure products span). If such polynomial reducible, multihomogeneity forces factors of complementary 0/1 multidegrees; grouping nonconstant factors exhibits partition I|J of actual factors with f=a⊗b rank-one across that flattening. This follows elementary factor homogeneity in each variable group: product homogeneous implies both factors homogeneous by comparing highest/lowest terms in integral domain. Thus reducible f lie in union over finitely many nontrivial partitions of rank-one flattening cones.

A linear subspace contained entirely in rank≤1 matrices of format N_I×N_J has dimension≤max(N_I,N_J): if two nonzero matrices have independent first AND second factors, their sum rank2, impossible; consequently all matrices share fixed first or second factor (after checking any two not proportional, third must share their common factor, otherwise one sum violates rank). max(N_I,N_J)≤N/min_i a_i. Therefore any linear system F⊂V^* of dimension >N/min_i a_i cannot be contained in any one reducible rank-one partition cone, and finite union proper closed subsets cannot cover its irreducible affine space. Generic f∈F gives irreducible polynomial, can impose other nonempty open linear restrictions simultaneously.

For irreducible f, actual nonzero pure zero section X∩ker f is irreducible (irreducible affine polynomial zero hypersurface, restrict to nonzero factor vectors nonempty open and map to pure products/projective Segre). Nonempty because for generic all but one factor, linear functional in last factor has nontrivial kernel dimension≥1. It spans ker f: if another linear form g vanishes on all those pure products, pulled-back polynomial g vanishes on dense open of hypersurface f=0, hence on all by polynomial closure. Nullstellensatz and irreducible principal prime ideal give g multiple of f, same multidegree forces scalar multiple. Thus annihilator of span exactly span f. Consequently after any prior quotient by subspace of ker f, images of these actual pure points still irreducible and span projected hyperplane. Generic successive such pure quotients preserve any finite family of subspace expected dimensions: at each step an irreducible spanning pure set avoids every finite proper subspace simultaneously (nonempty opens), so quotient reduces dimension only if subspace already ambient. This uses actual constrained section, not arbitrary generic linear line.

## 2. Single high→low pair gives ALL row functionals, not just nonzero

Let p total generic base pure marks (ordinary p=r; arbitrary active-count one-axis mixed also allowed). q=N−p=kS+1 with k≥1. Assume
 - k≥S−1;
 - base k+1 generic affine tangent spaces independent;
 - T=2k+1≤p and (k+1)S≤N−T;
 - D=p−2k > N/min_i a_i.
Fix a particular high group k+1 marks and low group k marks, T actual selected generic marks. Quotient by own T pure radial lines, W0 dimension N−T. High reduced tangent spaces A_i (i=0..k), dim S, have direct sum H0 (dimension (k+1)S). Indeed base k+1 independence and other T−(k+1) generic pure lines preserve directness after radial quotient by (k+1)S≤W0. Similarly low reduced tangent sum C0 dim kS direct, and for each high individual A_i, A_i+C0 direct (uses same k+1 base secant rank on this other subset and generic extra radial lines). Common generic opens of those finitely many rank statements. All selected radials independent.

Let F=C0^⊥⊂W0^*, lifted to V annihilating all T own pure radials and low tangent spaces. Its dimension
 N−T−kS=p−2k=D,
 using q=kS+1. By §1 irreducibility gate choose f∈F with irreducible multilinear polynomial, and nonzero restriction on every A_i (possible as each A_i+C0 direct, so each annihilator restriction nontrivial, avoid finite proper subspaces). Let K_f=ker f⊂W0 hyperplane. All A_i∩K_f dimensions S−1 and DIRECT because A_i direct. Sum Z of these dim (k+1)(S−1)≤kS by k≥S−1. C0⊂K_f dim kS, H0∩K_f dim (k+1)S−1≥kS.

Choose remaining p−T ACTUAL pure base marks generically in irreducible section f=0 (lift to actual X; original T already f-zero). Their images span K_f by §1. Successively quotient by these pure lines, each avoiding finite proper subspace sums as necessary. Final Q dimension q=kS+1, projected ker f dimension kS. Projected Z keeps dimension (k+1)(S−1) and stays direct sum of A_i zero parts, C0 keeps kS and fills final ker f, H0∩K_f fills final hyperplane, and H0 one f-nonzero direction survives. Thus high projected A_i retain S (their zero part injective plus f-nonzero), high sum spans Q, low group independent with coker UNIQUE f (up to scalar). All p original pure radial lines independent because extra quotient lines chosen independent in projected hyperplane. Denote projection π. Because quotient center ⊂ker f, exactly (π A_i)∩ker f = π(A_i∩ker f), no extra zero directions.

High actual relation space K=ker(⊕ π A_i→Q), dim (k+1)S−q=S−1. For relation v=(v_i), consider map
 v ↦ (f(v_0),...,f(v_k)) ∈ C^{k+1},
 sum zero. If all f(v_i)=0, each v_i∈π(A_i∩ker f), these are independent direct, so sum relation zero forces all v_i=0. This proves actual injective map from K. By elementary linear duality, functionals (v↦Σ_i λ_i f(v_i)) as λ_i freely varying span/realize ALL K^*. These are precisely genuine first-order last-vector motions of each high mark into given low last axis, induced on high kernel and evaluated in one-dimensional low coker. Thus full ROW FUNCTIONAL SPACE for this block, much stronger than pair min rank1. No abstract generic subspace assumption.

This proof constructs specialized real/complex pure points in f section only to witness nonzero rank minor; at such points high/full low ranks and K dimension exact. Component-evaluation matrix rank S−1 is rational/polynomial nonzero minor on generic actual base-mark parameter space (choose kernel/coker bases by nonzero pivots; unique low coker f scalar). Hence property true on nonempty open of unrestricted actual p pure marks. Apply for every prescribed high/low pair by label permutation and finite common opens. No simultaneous matching of their chosen f sections needed.

## 3. Global unequal/nonperfect rank

Given d last axes, a≤p active tangent owners (ordinary a=p), k=floor(a/d) as in hypotheses, H=a−k d high groups k+1, L=d−H low groups k. Assume q=N−p=kS+1. If H=0, basis groups independent directly (base k independent + p−k pure extras). Else at common generic base marks all high and low group ranks as §2, high kernel dims S−1, low cokers1. Actual variables λ_{H,i,L} for each high mark moving last vector into each low coordinate are freely independent, true chart directions. For each block high H→low L, induced row functional K_H→C can be chosen ARBITRARILY because §2 span onto. Choices independent across (H,L) since different λ slots, even if same high mark moves toward several low axes. Thus entire global induced transfer matrix can be any matrix from ⊕ K_H to C^L. In particular achieve rank min(H(S−1),L) exactly both signs. No reliance on individual edge full rank alone.

Baseline independent pure fibers pd unchanged by last motions. Initial reduced tangent map block by last basis groups; high kernel/coker as above. Schur rank lemma for finite perturbation by actual last vectors e_H+ε Σ λ e_L proves actual expected reduced rank min(a S,d q), full mixed min(Nd,pd+aS). This handles σ=1 with NONZERO unequal high kernel capacities, not just equal perfect. Conditions compatible with deeply balanced large fixed aspect because k≈n^{m−1}, S≈n, p≈const·N and D≈p≫N/min. No general σ≠1 inference. If H=0 and no low-high pairs, direct grouping as above.

## 4. Complete explicit nonperfect balanced family

m≥3 base factors affine dims (2n,n,...,n), one 2n and m−1 copies n. Let n≡1 mod m and sufficiently large. Then
 N=2 n^m,
 S=(m+1)n−m,
 d=(m−1)n−m positive and d<S,
 S+d=2m(n−1),
 k=(n^m−1)/(m(n−1))=(1+n+...+n^{m−1})/m integer since n≡1 mod m.
N=k(S+d)+2, so perfect expected real rank x=Nd/(S+d)=k d+2d/(S+d) BETWEEN consecutive r_floor=k d and r_ceil=k d+1, strictly since 0<d<S. Nonperfect genuine. At lower r_floor, q_floor=kS+2; choose all d groups occupancy k. Base k tangents independent (check base k+1 below), plus all other generic pure radials gives independent each slice since r_floor+kS=N−2<N. Thus expected lower rank. At upper r_ceil, q=kS+1, H=1,L=d−1, apply §3 with all active p=a=r_ceil.

Verify explicit gates eventually:
 k∼n^{m−1}/m, S∼(m+1)n ⇒ k≥S−1 for m≥3.
 Base expected N/(S+1)∼(2/(m+1)) n^{m−1}, ratio (k+1)/expected→(m+1)/(2m)<1. Thus base k+1 actual independent for large scale by explicit far-rank theorem AOP-FarRanks-Arbitrary-Aspects-Explicit-Recursion-And-PerfectFamilies.md (self-contained fixed-aspect lower bound; can check L_m≥k+1 at any n).
 (k+1)S+2k+1 ∼((m+1)/m)n^m <2 n^m=N, so initial direct holds.
 p−2k=k(d−2)+1 ∼((m−1)/m)n^m > N/min_base_dim=2 n^{m−1} eventually. Thus irreducible f gate actual.
 T≤p because d large.

All hypotheses eventually, both adjacent critical ranks expected. Deleting whole points below lower and adding above upper gives ALL secants expected for affine formats (2n,n,...,n,(m−1)n−m), n≡1 mod m sufficiently large. For m=3 total four factors reorder (n,n,2n,2n−3), comparable aspect (1,1,2,2), genuinely nonperfect and deeply balanced (h=q−S huge). This is not coordinate packet width or equal rounding. No priority claim vs literature, and no universal nonperfect or σ≠1 conclusion.
