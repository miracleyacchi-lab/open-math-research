# Full arbitrary-j distinct-site dense-star radial repair from varying actual conormal spans

Status: proposed complete lower-rank theorem, independent audit requested. Depends on DistinctSites-ExactLeading-NoSkew and general mixed Gram rank-stratification proofs. This removes the final small-room radial defects for every dense offset j=c−1 under explicit stronger h size gate. It uses only the actual joint multiple-site Q_i,C_i genericity, not the extra partial conditional jet dominance. No residual skew obligation exists in this distinct-site construction. No claim arbitrary non-dense offsets are covered.

## 1. Setting and stronger bounded-block gate

Keep the genuine distinct-site dense-star setup and all exact leading hypotheses of DistinctSites-ExactLeading-NoSkew: c=j+1,j≥2, q=M−γ−t(L+c)−j,r=q+j=L−k,R=L−ck−cj≥0 and R≤100j², L≥10000c⁴, M≥(L+c)^6,t≥j e3, at least 7 ceil(log2 j) nontrivial other factor blocks. Strengthen h≤L/(100c²). Thus k≥L/(2c), and the exact distinct-site leading list E has independent jk+j²=r−j−R columns:
own polar K_i columns, directed cross columns, and own Q_i(v_i) diagonal values. The only normalized kernel directions are the j genuine own radials, with corrected residuals
R_i(v_i)=C_i(v_i)−H_{Q_i}(v_i)s_i H_i^{(i)}(v_i).
Here Q_i,C_i come from the actual simultaneous direct-sum osculating span restriction at the distinct old anchor sites; they are genuinely jointly general. All other actual first/quadratic jets may correlate arbitrarily.

## 2. Generic scalar Hessian corank is uniformly small relative to each K_i

Let a0=2c. The GeneralJ-MixedGram-RankStrata lemma applies to rank-a0 full-column matrices because L≥2a0(a0+1)h+a0, by h≤L/(100c²) and the L gate. At each a0-plane U, the number of independent linear conditions on a mixed symmetric Hessian H for HU=0 is the rank of the mixed Gram derivative, by linear duality. That lemma bounds codim_U plus the mixed derivative rank below by a0 L−binom(a0,2) (basis frames and Grassmann strata differ by constant GL_a0 dimension). Varying U of dim a0(L−a0) therefore gives the entire kernel-plane incidence over the mixed Hessian coefficient space dimension at most total dimension −a0(a0+1)/2.

If a mixed H has exact corank d≥a0, its fiber in that incidence is Gr(a0,d) of dimension a0(d−a0). Hence corank-d H stratum codim at least
a0(a0+1)/2+a0(d−a0)=a0 d−a0(a0−1)/2.
For a general r-tuple of mixed Hessian rows Q_i, at fixed projective λ its scalar combination H_{Q_i,λ} is arbitrary mixed Hessian. Vary λ∈P^{r−1}; generic coefficient incidence excludes all d with codim>r−1. Thus for every nonzero λ,
corank H_{Q_i,λ} ≤ max(a0−1,(r−1)/a0+(a0−1)/2) ≤ L/(2c)+c.
The final coarse bound uses L≫c². It holds on a nonempty open for every Q_i simultaneously (finite sites). No generic row subspace K_i is assumed. Since
k=(L−R−cj)/c ≥ L/c−101c
by R≤100j² and L≥10000c⁴, we get uniformly every true K_i, every nonzero λ,
rank(H_{Q_i,λ}|_{K_i}) ≥ k−corank H_{Q_i,λ} ≥ L/(2c)−102c > 3.         (CorankGap)
All these integer ranks therefore are at least 3. This uses the rank-strata lemma only for a single moderate a0, and handles all possibly larger coranks via the Grassmann fiber count.

## 3. The actual conormal span over varying preceding velocities has dimension at least three

Inductively suppose E and a chosen list of a distinct actual radial vectors, 0≤a<j, are generically independent on current genuine data. Choose an index i not yet in that list. Write w=v_i for its moving velocity, and let z be the tuple of all other j−1 independent velocities. Denote by V(w,z) the actual output subspace E(w,z)+span(the a prior corrected radials). For generic w,z it has rank m0+a and hence conormal dimension
r−(m0+a)=j+R−a≥1.
At fixed generic w, take the linear span Λ_w in (C^r)^* of all V(w,z)^⊥ as z ranges a generic rank-good open (a vector-space span, no generic projection replacement).

We claim dim Λ_w≥3. Suppose instead ≤2. Fix any other existing site l≠i (exists j≥2). For every generic z there is a nonzero λ∈Λ_w annihilating V(w,z), in particular all its E generators H_{Q_l}(v_l)K_l. This implies
H_{Q_l,λ}(v_l,K_l)=0.
For fixed nonzero λ∈Λ_w the equation is linear in v_l of rank exactly rank(H_{Q_l,λ}|_{K_l}) (transpose of its restricted symmetric form map), at least 3 by CorankGap. Thus the incidence over projective λ of dimension≤1 has v_l projection dimension≤L−3+1=L−2<L. It cannot contain generic v_l. But the projection of the previous-velocity generic rank-good open z to v_l is dense, and every such z had some λ. Contradiction. This argument only needs one previous site's OWN K_l polar columns, present in the actual E regardless of how its radial correlates, and holds for arbitrary correlated actual K and prior radial data.

Consequently for one such generic w0 choose at most three preceding tuples z^{(1)},z^{(2)},z^{(3)} from the good open whose actual conormal subspaces together span dimension≥3 (choose subspaces successively adding dimensions until 3, and allow repeated/additional arbitrary tuple slots if already reached earlier). These fixed tuples have the same conditions for generic moving w: each V full required rank and the sum of their annihilator subspaces dimension≥3 are open rank conditions, nonempty at w0. Indeed on full-rank pivot charts the conormal spaces are algebraic rational kernel subspaces, so the dimension of their sum is a determinantal-open property. We do not require uniform fixed choices of the tuples across actual aux; rather we count their finite number of parameters below.

## 4. Uniform three-conormal cubic coefficient count: add the new true radial

The previous step is conditional only on generic E+prior independence. Suppose for some actual correlated data the new radial R_i(w) were generically in V(w,z) (generic in all velocities). Since E+prior is full rank generically, membership is equivalent to all augmented maximal minors identically zero, so holds on the entire rank-good open. In particular it holds for all generic w at the three chosen preceding tuples of §3 (alternatively choose those tuples in the dense open of generic failure; the conormal span contradiction works with any desired dense z open). We may therefore use the same three tuples and conormal-rank≥3 condition.

Fix all Q_l,C_l for l≠i and the Q_i tuple; the genuinely joint multiple-site coefficient result ensures C_i is generic in its full mixed cubic coefficient space. Allow the following as arbitrary correlated auxiliary parameters:
- all j² first-jet matrices B_l^{(s)}, cost≤j² r L; K_l and sectional/cross A_l,s_l determined on finite rational pivot charts from these;
- the entire moving site's active linear quadratic tuple H_i^{(i)}, cost r H2dim (no partial conditioning needed);
- the three preceding velocity tuples, cost 3(j−1)L;
- all a previous radial vectors evaluated at each of those three tuples, arbitrary independent r-vector constants, cost 3 a r. Their actual quadratic corrections at other sites need not be counted separately, as no derivatives in their velocities are required.
Thus
A_three = j² rL + r H2dim + 3(j−1)L + 3 a r.
This enlarges every actual correlation with C_i; all matrices of the three V(w,z^{(s)}) are now fixed functions of w independent of the varying C_i coefficients. In particular their conormal sum condition and generic full-rank condition are constructible restrictions on these auxiliary data.

For any fixed such admissible aux, choose H3dim moving test velocities w_l from their simultaneous good rank open with independent mixed cubic evaluation vectors. Such vectors span the entire mixed cubic dual even on an arbitrary dense open, since a homogeneous polynomial vanishing on that open is identically zero; choose independent vectors successively. At each test w_l, actual R_i(w_l) belongs to all three tested V if the putative generic membership holds. Their intersection has codimension equal to dim sum of annihilators≥3. Since the quadratic correction H_Qi(w_l)s_i H_i^{(i)}(w_l) is fixed, this imposes ≥3 independent linear affine constraints on C_i(w_l). Joint evaluation of the arbitrary r-row mixed cubic coefficient tuple at H3dim independent evaluation vectors is surjective onto all these r-vector values independently. Thus the C_i coefficient fiber of such generic membership has codimension at least 3 H3dim for every fixed admissible aux. We need not count the test velocities chosen depending on aux: the condition of generic membership is already a constructible polynomial-identity condition (vanishing coefficient minors with rank-good chart), and testing gives a uniform fiber dimension bound for each aux. The three conormal-span condition itself can likewise be expressed by existence of a point w0 with specified nonzero minors, followed by open genericity.

If
3 H3dim > A_three,        (ThreeRad_a)
the union over all correlated auxiliary data has proper coefficient projection. Indeed for fixed aux the incidence codim bound just proved holds and their parameter dimension is A_three, with finite charts. It holds for every fixed other Q,C coefficient tuple in its generic open; equivalently the joint failure incidence is constructible and has proper generic fibers in C_i, so generic actual Q,C avoids it. Therefore the new true radial independently augments E+prior at generic velocities. Repeat for a=0,...,j−1; the finite list of actual open conditions remains nonempty, and generic preceding choices allowed to depend on all actual data. This is a uniform rank repair, not independent assignment of correction coefficients.

## 5. Arithmetic and exact dense-star lower conclusion

With h≤L/(100c²),
H3dim≥(1−3/(100c²))L³/6,
H2dim≤L²/2,
r≤L−L/(2c).
Thus
3 H3dim ≥(1/2−3/(200c²))L³,
A_three≤(1/2−1/(4c))L³+j²L²+6jL
for all a<j. The cubic margin 1/(4c)−3/(200c²)>0 strictly dominates j²/L+6j/L² under L≥10000c⁴. All gates ThreeRad_a hold, including R=0. Hence all j actual radial columns independently repair the exact distinct-site leading kernel. The actual original ε product-chart normalized matrix retains its leading independent columns and these genuine normalized radial derivatives; their nonzero limiting minor persists for actual nonzero ε. There are no remaining skew directions. The true lower rank cγ+(ct+j)(L+c) is achieved.

This proves the dense-star lower offset j=c−1 for all rooms R≥0 within the broad size assumptions here (R≤100j²), and larger rooms have the previously accepted common-site theorem under weaker h constraints. In particular the primitive mixed-perfect room R=0 is now covered for arbitrary j, not just c5. The adjacent grouped upper rank c(t+1) fills as before because r≤L<L+c. This does not cover other offsets j<c−1, nor arbitrary upper states yet without a separate exact projection/augmentation argument, nor all AOP formats. Independent mathematical audit of the distinct-site leading, mixed rank strata and the uniform three-conormal incidence is required before promotion.