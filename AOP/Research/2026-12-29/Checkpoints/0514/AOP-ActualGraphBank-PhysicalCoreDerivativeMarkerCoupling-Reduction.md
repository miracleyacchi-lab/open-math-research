# Actual graph banks incorporating physical core tangent derivatives into the Cauchy marker map

30 December 2026 JST. **New structural lemma / partial reduction for independent audit, not a full rank theorem.** It uses the established pure-section machinery and exact Cauchy marker rank candidate AOP-GenericCauchyMarkerTensorSubspaceRank-WronskiIncidence-BothSigns-20261230.md SHA256 95ba3ec06bda21b0f86ebc6cd1b172190e6cc40a50ac35d216c8e6f23b6818d6. Goal W≪reduced period regime; genuine residual after this lemma explicitly stated.
 
## 1. Actual finite core projection and pure spans
 
Physical Y product ≥2 actual nontrivial factors, projective dim D→∞, vector W. Fix M≥2 (eventually M≤D), take H=D+1−M≥1. Choose M+H=D+1 generic multilinear covectors g_1,...,g_M,h_1,...,h_H on Y, independent. Actual Segre X=projective pure Y, generic linear projection
  π:X→P^D, [y]↦[g(y),h(y)]
is everywhere defined because a generic codim D+1 linear center misses X (incidence of a true pure point and sections gives strict dim deficit). Pullback hyperplane bundle is actual Segre very ample; hence fibers zero-dimensional (any projective positive-dim fiber would contain curve and conflict with ampleness). Proper quasi-finite ⇒ finite, image dim D⇒whole P^D. In char0 generic projection separable/unramified on a dense open; for generic choice of target coordinate basis, branch locus does not contain the target h=0 coordinate plane P^{M−1}. Thus actual h=0 pure section projects onto P^{M−1}, generically with full differential of π and dh on actual affine core tangent surj onto C^H. More directly h=0 generic complete intersection smooth of codim H; actual derivative dh full. Choice of generic g projection on this section dominant as finite target restriction. H≥1,M≥2 ensures h=0 dimension M−1≥1, smooth and connected by ample/Koszul ⇒ irreducible. Same g=0 section dimension H−1≥0 (could be finite); all sections reduced by Bertini generic (basepoint-free actual H line bundle), exact degree-one span via Koszul:
  actual pure spans ker h=K⊕G, ker g=K⊕J,
where split Y=K⊕G⊕J dual to chosen forms (dim G=M,J=H, K common kernel). For length t≤D, negative O(-jH_line) cohom vanishes below D on actual projective product by Künneth; twisted ideal Koszul yields H^0(I_Z(H_line)) exactly defining forms (for t=D finite reduced still same degree-one span). Thus actual pure kernel span precise. 
 
## 2. Graph-bank subspace and its entire actual pure kernel span
 
Physical B factor V_B decomposed as B0⊕A⊕R with dim B0=m, dim A=M, dim R=r, A coordinate dual covectors m_α, extend by zero outside A. Actual b=m+M+r. Extended linear space U=B0⊕J (dimension m+H); this is a linear auxiliary space for actual tangent coordinates, NOT a physical factor replacing core. For each α choose any L_α⊂U* (ell∈B0*, h∈J*). Define true base multilinear covectors
  F_α={g_α⊗ell + h⊗m_α : (ell,h)∈L_α},
  F0=direct sum F_α⊂(Y⊗B)^*.
These are genuine bilinear in actual base core product and actual B; h is linear combination of actual h covectors. Different α have disjoint coordinate blocks in chosen linear split of ambient tensor: G_α⊗B0 and J⊗A_α form one coupled U block. Thus dim F0=Σ dim L_α, no accidental dependence.
 
Claim F0^⊥ spanned by actual pure Y×B products for EVERY L_α, not just generic. Decompose base tensor into these M coupled U blocks and free direct corner:
  K⊗B; G⊗(A⊕R); J⊗(B0⊕R).
Free corner lies in actual pure span of F0^⊥: true g-zero section pure-span K⊕J⊗(B0⊕R), true h-zero section pure-span K⊕G⊗(A⊕R); every such actual pure product annihilates F0, these cover all free corners. Here notation means actual pure core reps times arbitrary actual B vectors. For each α and any u=(w,x)∈L_α^⊥⊂B0⊕J, finite projection surjective gives actual pure y with target [g=eα,h=x]; scale representative so literal g=eα,h=x. Actual B vector b_phys=w+eα^A nonzero. Then fβ(y⊗b_phys)=0 for β≠α because both gβ,mβ zero, and fα evaluation ell(w)+h_coeff(x)=0 by u. Its projection into coupled U block α exactly u, all other coupled blocks zero, remaining contributions only free corner already spanned. Thus actual pure span contains every coupled Lα annihilator and all free corner, exactly F0^⊥. No fake linear radial generators. 
 
Consequently marker bank can capture actual core derivatives while retaining pure-span basis construction; unlike direct banks gα⊗Lα, cross sum terms crucial.
 
## 3. True owner tangent quotient contains exact extended Cauchy marker map
 
Choose actual owner core y with h(y)=0, g(y)=a arbitrary generic nonzero M-vector (scale representative), from actual finite projection, and smooth dh full rank. Choose actual owner B vector b_phys=(0,a,r_i) in B0⊕A⊕R, r_i arbitrary in R. Then every graph bank f annihilates this actual owner radial. Its actual affine tangent variation δy⊗b + y⊗δb uses δy in genuine core affine tangent and arbitrary actual δb. Evaluate fα for (ell,h_coeff)∈Lα:
  dgα(δy)ell(b)+gα(y)ell(δb)+h_coeff(δy)mα(b)+h_coeff(y)mα(δb)
  = a_α [ell(δb_{B0}) + h_coeff(δy)].
Because b_{B0}=0,h(y)=0,mα(b)=aα. Actual derivative vector (δb_{B0},dh(δy))∈U is onto U: B0 variations arbitrary, actual core dh full rank H, independent factor arms. Core radial δy=y has dh=0 so no artificial extra radial direction. Existence of δy from actual tangent, not arbitrary ambient core. Therefore for n such active owners with actual last vectors z_i∈C^d, their base-arm image in F0^*⊗C^d is EXACT the Cauchy marker matrix with ambient U, Lα subspaces, scalar a_iα and z_i, actual tangent components. In particular if all Lα equal L, M (L/ dim U)(1−L/dim U)>1, generic actual a_i and z_i give projected rank min(n dim U,d M L), by standalone theorem. Because actual projection of h=0 pure owner section onto P^{M−1} dominant, generic a lists attainable; finite other true owner-rank opens can intersect, as long actual original labels independent.
 
We can arrange n prescribed owner radial labels independent if r(W−H)≥n with slack: actual h=0 pure span K⊕G dim W−H. Take a spanning pure basis there with arbitrary independent R-coordinate directions, gives independent projections of y_i⊗r_i onto Y⊗R for a subset up to r(W−H). Nonempty rank open on irreducible h=0 pure product with free R choices, intersects generic g projections and true core smoothness. Actual B A component tied to g does not spoil independence of R-projections. Then extend these original p labels by other true pure representatives to a basis of F0^⊥ using §2 if dimension matches. This gives actual (not synthetic) sparse witness with extended marker torsor.
 
## 4. Residual directions and limitation
 
Full base Segre projective dim S=D+b−1. Extended captured tangent dimension dim U=m+H; remaining reduced geometric directions
  S−dim U =2M+r−2
since D=M+H−1,b=m+M+r. H may be D−O(M), so this lemma incorporates almost all core projective derivatives, rather than old reserve design ignoring them. If r=0, remaining dim 2M−2 constant. But when local n≫W (large reduced period), need r≥~n/W to fit independent owner marks, so residual r can grow. Additional true covectors beyond F0 required to see these directions. They might be supported G⊗(A⊕R), where owner projection is actual (a,(a,r_i)) in lower two-factor space and residual derivative exactly (δg,δb_A/R), since generic finite projection unramified. For instance antisymmetric forms gα⊗mβ−gβ⊗mα vanish on owners and see relative δb_A−δg, but leave M−1 diagonal projected motions and reserve directions; this alone insufficient. Coupling additional covectors must preserve actual pure kernel span and true owner marks, and enforce exact residual fractional rank of these directions. A simple separated F_res cannot infer full AOP due rounding and zero inter-bank transfer. Thus standalone graph-bank lemma useful, but not proof of W≪period case. 
 
No claims for arbitrary rank final or proof on basis of synthetic U; U here only records actually surjective tangent arm coordinates. H3 remains paused.
