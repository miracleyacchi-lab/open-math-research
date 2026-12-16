# RECT-H3 audit 05 — mixed radical, moving radial correction, sharper integer contact flag

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Integrated candidate: 406860f29b06ae98dba887dbedf753496ea0803d. Official strict range 4 <= a <= b < c < (a-1)(b-1), L=a+b-2, r=ceil(abc/(L+c)), E=ab-r, sigma=rL-cE. This audit treats the genuine long-third defect setup c>L, E>L, not an added assumption on the final theorem.

## Frozen dependencies

Relative to Friedland/Workstreams/RECT-H3/:
- 2026-12-15/uniform-high-rank-contact/{PROOF,LIFTS}.md, non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md, omitted-label-and-gale-displacement/MIXED_RADICAL.md at fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9.
- 2026-12-16/affine-fiber-and-split-global-ranks/CONTACT_FLAG.md, exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md at f70b09a79db95ca44c55c0a1eed4457b3b448250.
- 2026-12-15/first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69.
- 2026-12-16/all-first-axes-from-25/CROSS_COST.md at fc29f194675232a073a87817aef5ecbf99bffc40.

## 1. Geometric audit

Let W annihilate the radial pair span, K_i annihilate pair tangent i within W, T:C^c -> W be a general right null vector in the generic constant-rank kernel bundle, P=im T, p=dim P, F_i=Tz_i, P_i=P intersect K_i, s=dim P_i, w=p-s. Let B_i be the kernel of evaluation of P on the projective pair tangent, J_i the radical of H_{F_i} restricted to B_i, m=dim J_i, j=L-w-m. S=sum J_i, H=dim S, Z=S^perp in W, Z_i=Z intersect K_i. All ranks and dimensions are taken on the simultaneous symmetric generic open.

Common radical: fix dot T=0, a velocity eta_i in J_i at one label, all other pair velocities zero. The radial equations vanish. H_{F_i}(eta_i,-) annihilates B_i, hence is canceled by a third velocity whose T-image is in P. These are true incidence tangent equations because the generic kernel bundle is smooth. Integrate the tangent and extend G in P_i as a local section. Since dot T=0, dot G lies in P. Differentiating singularity against u in B_i gives H_G(eta_i,u)=0. Conversely F_i is in P_i. This confirms the common radical identity without choosing independent contact planes.

If p<c, the LIFTS containment ker(T) tensor P^perp in sum z_i tensor J_i gives S=P^perp. At p=c, s>=2, the shadow improvement uses exact contact movement of U:P -> W/P annihilating S, with U(F_i)=0 and U(G)=u_0 for independent G in P_i. The realization keeps pair i stationary, so differentiation of G implies u_0 annihilates B_i. Therefore sum B_i=S. The s>=2 gate in the long-third case follows from the balanced-grid proof of directness of stationary-third tangent arms: balanced row and column maximum degrees sum to at most ceil((a+b)c/(L+c))+1<=c, because (c-1)(c-2)>=a+b. Full-spark third factors give directness. A nonzero dependence has nonzero projective third velocity, hence the fixed-T third projection dimension rho is at least 2 at full support. With rho=p+2k+lambda-2w-j and 2k+lambda<=L, this implies 2s>=c-L+j+2.

Enlarged radical: at full support, B_i(Z)=B_i by the preceding shadow equality. For G in Z_i replace an independent G0 in a basis of P_i by G0+epsilon G, keeping F_i fixed in the basis of P. The moving P remains in Z. All pair evaluations retain rank w by openness and the upper bound from Z; all B_l stay fixed. Lift F_l into the corresponding P(epsilon) intersect K_l by constant rank and recover z_l via a varying isomorphism T(epsilon):C^c -> P(epsilon). At i keep F_i unchanged. These are actual incidence points, so the common radical identity and subtraction give H_G(J_i,B_i)=0. Replacing F_i by F_i+epsilon G separately gives rank G<=rank F_i by the rank minors. For p<c, Z=P.

Contact tensor flag: write M_P=sum P_i tensor J_i, M_Z=sum Z_i tensor J_i. A linear functional U on P tensor S killing M_P lifts to P -> W, and exact contact movement realizes it with pair velocities in B_i. Differentiate the actual moving Z: radial equations ensure its derivatives lie in the original W modulo Z, since Z kills B_i. For each G in Z_i extend G within Z_i; differentiate singularity against J_i and use the enlarged mixed radical. This derivative kills M_Z and extends U. Duality shows M_Z intersect (P tensor S)=M_P. By the contact identity of LIFTS and the common radical identity, dim M_Z <= rm-nu-sigma+(dim Z-c)H. This step remains conditional on the genuine defect setup and earlier contact-lift/constant-rank identities.

## 2. Moving radial correction and small-set estimate

In a relation sum G_i tensor X_i=sum G'_l tensor R_l with selected labels I, G_i in Z_i, X_i tangent lifts annihilating Z, independence of radials implies G'_l in Z. Vary only an outside pair j, possible by submersion of the generic kernel-bundle family. Apply the Grassmannian derivative of Z to the fixed relation, not a hypothetical extension of that relation. The left terms vanish using constant-rank sections of Z_i and the fixed selected pair tangents. The right terms give -G'_l(dot R_l), so G'_j kills the arbitrary outside velocity, hence belongs to K_j. This confirms MOVING_RADIAL.

For a selected k-set I with V_I=intersection Z_i nonzero, tensor a scalar relation among J_i with any G in V_I. A nonzero outside radial coefficient implies V_I lies in that outside K_j. Generic symmetry of the coefficient maps implies a nonzero coefficient is possible at every outside label (possibly in different relations). The outside first marks span the first factor since r>ab/2 and k<a. This would force V_I=0. Thus only selected radials occur.

Write A=a-1, B=b-1, n_1=dim pi_1 J_i, n_2=dim pi_2 J_i. In an ambient lifted relation project modulo the selected second-factor span. Independence of selected first factors implies each second velocity belongs to the selected span modulo its own line. Generic rank symmetry says the other k-1 marks have rank min(k-1,B-n_2) in the quotient by the own line and pi_2 J_i. The possible second velocity has dimension at most (n_2+k-1-B)_+ per label. Projection of relations to second velocities is injective because if they vanish, independence of selected second factors forces all first velocities to be radial. Interchange axes for the other bound. This proves, at V_I nonzero,

    D_k=dim sum_{i in I} J_i >= f(k)=k(m-delta_k),
    delta_k=(k-1-max(A-n_1,B-n_2))_+.

## 3. Sharper integer flag inequality

Define tau=min{k in [1,a]: k(L-k+1)>=E}, K=ceil(E/(b-1)). In this region 2<=tau<=K<=a. Indeed E>L and E<ab/2; at k=K, k(L-k+1)>=k(b-1)>=E. The quotient by selected k full pair tangents before dividing out remaining radials has dimensions (a-k)(b-k). The r-k other generic pair products span it whenever r-k>=(a-k)(b-k), equivalently k(L-k+1)>=E. Hence V_tau=0, using both tangent arms instead of only one.

Let g=dim Z-w, V_k=intersection_{i<=k} Z_i and Delta_k=dim V_{k-1}-dim V_k. Generic rank symmetry and submodularity give nonincreasing nonnegative integer Delta_k, Delta_1=w, Delta_{tau+1}=0. Omission of any label leaves S, since otherwise symmetry gives r independent contributions, contradicting H<=E<r. In the filtration of M_Z by V_k tensor S, the k-th graded piece contains at least Delta_k D_{k-1}+Delta_{k+1}(H-D_{k-1}) independent directions. The first k-1 labels supply the first term; choose a basis of the remaining contact quotient from the later labels j>k, possible by omission, for the second term. Each such vector supplies Delta_{k+1} coefficient directions by generic symmetry of intersections. Summation yields

    dim M_Z >= gH + sum_{k=1}^tau (Delta_k-Delta_{k+1}) D_{k-1}.

Set alpha_j=Delta_{j+1}-Delta_{j+2} for 0<=j<=tau-1. Then sum alpha_j=w, sum j alpha_j=g. Positive alpha_j implies V_j nonzero, so the small-set estimate applies to every weighted term. Set f(0)=0. The integer function f(j)=jm-j(j-1-max(A-n_1,B-n_2))_+ is concave: slopes are m until the breakpoint, then decrease. Among w integer indices in [0,tau-1] of total sum g, the minimum sum of f occurs at extremes. Indeed any two interior indices 0<x<=y<tau-1 can be replaced by x-1,y+1 without increasing the sum by concavity; the sum of squares strictly increases, so the process terminates with at most one interior index.

Write g=q(tau-1)+s_0, 0<=s_0<tau-1. Combining upper and lower bounds proves the necessary inequality

    q f(tau-1)+f(s_0) <= rm-nu-sigma-(c-w)H.       (*)

Also g<=(tau-1)w. This strengthens the older EXACT_CONTACT_FLAG inequality g(m-delta_{K-1}) <= RHS since delta_{s_0}<=delta_{tau-1}<=delta_{K-1}. It retains the integer remainder rather than charging the worst loss for every unit. No numerical rank assumption is made. This is a new combination/refinement relative to the cited formula, not a claim of global priority over all parallel manuscripts.

Examples of strictly stronger scalar rejection (not asserted to be realizable defect data or to pass all other necessary tests):
- (25,100,250), L=123,r=1676,E=824,sigma=148,K=9,tau=8; w=5,m=117,j=1,n_1=24,n_2=99,g=35,H=784,nu=1. Old LHS 3850 <= RHS 3863; new LHS 3885 > RHS.
- (24,64,145), L=86,r=965,E=571,sigma=195,K=10,tau=8; w=1,m=85,j=0,n_1=23,n_2=63,g=4,H=566,nu=1. Old LHS 308 <= RHS 325; new LHS 328 > RHS (nonzero remainder).

## Status

No contradiction found in the inspected geometric arguments. The refinement is a necessary condition, not an unrestricted proof by itself. TWENTYFIVE/FORTYEIGHT coverage, selected-count submersion, axis-cut incidence counts, and all earlier dependencies have not been fully independently audited. No new auxiliary matrix replay (2,757 remain), Lean proof, external review or official submission. No H2 changes. The integrated H3 candidate covers the entire domain on paper; final independent certification remains open.
