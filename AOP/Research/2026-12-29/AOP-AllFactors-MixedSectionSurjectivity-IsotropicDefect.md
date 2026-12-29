# Free section restriction surjectivity and dual isotropic mixed Gram strata

Status: proposed two exact standalone linear-algebra / incidence lemmas. Independent audit requested. They replace losses from subtracting all forbidden within-block coefficients and give a much stronger mixed Gram rank-strata gate than prior block-removal lemmas. No new all-format AOP theorem claimed without application checks.

## 1. Mixed quadrics restrict onto ALL symmetric forms on a block-avoiding section

Let V=direct sum V_i, mixed symmetric coefficient space H=(direct sum Sym² V_i)^perp inside Sym² V*. Let E subset V be any subspace with E cap V_i=0 for every original block. Then restriction H→Sym² E* is surjective. Dual map Sym² E→mixed quotient Sym² V/(direct sum Sym² V_i) has kernel consisting of block-diagonal symmetric tensors T in Sym² E. Regard T as symmetric linear map V*→V. Since T in Sym² E its image lies in E. Since block diagonal, each image of V_i* lies in V_i as well, hence in E cap V_i=0. So T=0. Dual injectivity gives surjectivity.

In conditional own-diagonal section construction, know b−1 full combined dedicated row maps, with kernel N of dimension r_last+k and rank C_dim=sum known row sizes. Choose U_last a general r_last-plane in N and C any general complement of N (optionally decomposed into known inverse sections); E=C+U_last has dimension L−k. The choices parameterize all general E of that dimension: for generic E the intersection E cap N has dimension r_last, and any C complement to E cap N inside E projects onto V/N. Conversely C+U_last yields such E, so this is a dominant free choice conditional on those known maps. Choose C's summands as inverse of known combined map. Since full dedicated B onto, actual last B|N onto; a generic U_last within N makes B_last|U_last invertible (nonempty open for each actual B). This additional open doesn't change conditional freedom of E: choices (C,U_last) were arbitrary independent of unknown full last map, actual joint data plus choices irreducible and complement condition open. The known partial last rows T also impose no extra constraint on E beyond these open choices; on U_last they have rank equal to number selected rows by full last invertibility. Conditional genuine Q remains generic given known maps, known partial rows and free (C,U_last), since section choices added independently over that base. Thus if k>=h, a generic E avoids every original block (dim E+dim V_i<=L). The actual graph-adjusted sections of full B use E unchanged, only its decomposition varies via G, so mixed Q rows on E become arbitrary independently generic full symmetric forms, even while graph G may correlate with them. No F_mix subtraction needed in own-section rank spectra or mixed homogeneous fibre cuts. Within E arbitrary disjoint section subspaces U,Z have fully free symmetric cross coefficients as well. This does NOT hold for arbitrary non-free E intersecting original blocks.

## 2. Dual isotropic incidence for mixed Gram rank strata

Let W subset V dimension a>=1. Define
ell(W)=dim[(W symmetric-product V) intersection (direct sum Sym² V_i)].
Here W symmetric-product V is the linear span of tensors w⊙v; dimension aL-binomial(a,2), because annihilator in Sym² V* is Sym²(V/W)*. Its mixed quotient rank is e(W)=aL-binomial(a,2)-ell(W), also rank of mixed Gram differential at any full-column frame spanning W by linear duality.

Assume L>=2a+2h. Then for each exact defect ell≥1, the locus in Gr(a,V) with that defect has codim>=ell. Thus every stratum has codim+mixed Gram rank>=aL-binomial(a,2), exactly compensating the whole mixed-coordinate loss. Proof via an incidence with nonzero block-diagonal tensors T, rather than removing many blocks.

For fixed W, nonzero T in the above intersection is a block-diagonal symmetric map V*→V whose associated bilinear form on V* vanishes on S×S, S=ann(W) dimension L−a (since T lies in W⊙V). Conversely this isotropy is exactly that membership (projection tensor to Sym²(V/W) zero). Let rank T=t>0. Quotient V* by radical dimension L−t gives a nondegenerate symmetric t-space. If projected isotropic image of S has dimension b, then b<=floor(t/2), and b>=t−a (since S∩rad dimension L−a−b<=L−t). Hence t<=2a necessary. All over C char0, no real signature issue.

Fix T rank t. Count S of dimension L−a with projected isotropic b-plane:
- choose isotropic b-plane in its nondegenerate quotient: dimension b(t−b)-b(b+1)/2. This is the usual exact orthogonal Grassmann dimension, directly from ordinary Grassmann tangent map to Sym² of the b-plane surjective by nondegenerate form: choose linear images paired dually with its basis to realize any symmetric infinitesimal restriction. Equivalent sequential isotropic basis count. If strata have multiple components same dimension.
- choose S∩rad dimension L−a−b in radical L−t: dimension (L−a−b)(a+b−t);
- choose graph of projected b-plane into rad/(S∩rad): dimension b(a+b−t).
Thus codim of this S stratum in Gr(L−a,V*) (dimension a(L−a)) equals
(t−b)(L−a−b)+b(b+1)/2
>= (t/2)(L−2a),
using b<=t/2<=a; all factors nonnegative. Finite choices of b. This lower bound is uniform in every fixed T, no generic signature.

Vary projective nonzero block-diagonal rank-t tensors T. For each block rank t_i (sum t), symmetric rank-t_i variety dimension t_i(2 n_i−t_i+1)/2<=t_i n_i<=h t_i; zero blocks contribute0. Hence projective rank-t locus dim<=h t−1. (Finite block rank patterns.) Therefore incidence
I={(W,[T]): 0≠T in W⊙V and block diagonal}
has dimension at most dim Gr(a,V)−1−t[(L−2a)/2−h] in each rank-t stratum, hence <=dimGr−1 by L>=2a+2h. For exact ell(W)=ell, the fibre in I is the full projective linear space of dimension ell−1 (no choice rank restriction needed after finite union), so standard fibre-dimension inequality gives dim stratum<=dimGr−ell. This proves desired exact compensation. Ell=0 obvious, finite refinement by defect/rank constructible. No h*a or a²*h gate. Frame version same codim via constant GL_a fibres.

## 3. Consequences used for actual freely generic section and scalar corank

For fixed general E dimension r, each of finitely many above W strata has relative codim in Gr(a,E) at least ambient codim (or empty): flag incidence choosing E containing W has fibre dimension (r-a)(L-r), and projecting to general E yields dimension <=dim stratum −a(L-r). Therefore e(W)+relative codim>=aL-binomial(a,2). For fixed rank-r A with image E, choose r independent input columns onto E. A shifted mixed-Hessian cross rank <=p<r condition chooses a=r-p kernel plane W⊂E, prescribes H|_(W×V) costing e(W) for each W (inconsistency only stronger), varies W in Gr(a,E). When L>=2a+2h the codim is thus >=a(L-r)+a(a+1)/2, no -a h loss. Uniform in such actual correlated A and shifts. Conditional generic row Q with free E genuinely independent conditional known rows as above permits independent scalar test incidences. If r> L/2, some large a near r/2 may not meet gate for huge h; use ordinary MixedSpan there. In proposed b1,d1 delicate intermediate d0<=2c and h<=L/(4c), gate easily holds.

Also varying W in full Grassmann gives mixed symmetric Hessian corank>=a locus codim>=a(a+1)/2 when L>=2a+2h. For corank exact d>=a, fibre Gr(a,d) dimension a(d-a), hence codim>=a d-a(a-1)/2. Generic r-row tuple scalar combinations then all corank small once this exceeds r-1. This is a stronger gate than prior MixedGram-LinearH-GenericSection (needed L>=5 a h+a) and prior recursive block-removal. It does not rely on the global nonfree skew quotient or claim any generalized Buchsbaum–Rim syzygy resolution.

Applications still need actual conditional independence and complete quantitative budgets. In particular these results remove F_mix loss on freely generic own sections and small-a h-loss in freely generic cross section, but do not magically establish genericity of the special long-block projected conormal planes in ComplementarySlope-TriangularReduction.
