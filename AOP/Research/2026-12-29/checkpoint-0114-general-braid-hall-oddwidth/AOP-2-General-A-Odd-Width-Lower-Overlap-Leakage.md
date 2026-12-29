# General odd-b critical lower-rank theorem with genuine recovery of width-one old tangent relations

30 December 2026 JST. New arbitrary-a and arbitrary-gap symbolic lower-rank proof, pending independent audit. Uses actual commutator motifs, their global residual spanning method, and odd-width physical solve from the preceding general notes. It explicitly repairs the extra h(h−1) old tangent dependencies caused by the width-one block; without this repair the naive odd-width floor claim would be wrong.

## Statement / arithmetic

Take a odd≥3 or even≥6, b=2m+1,c=2m+1+s,p=a−2,q=s−p≥2. Let h=floor(a/2), d0=a−h, ℓ0=a−2h (0 even,1 odd), and r=am+h+e. For the fixed-gap eventual critical floor, choose e by
    h+e = ceil(a(q+2)/4)−1
if a(q+2)/4 integer (so actually one less), or floor(a(q+2)/4) if noninteger. Equivalently h+e is the greatest integer STRICTLY less than a(q+2)/4. This is the eventual critical floor because the exact rank quotient is
    abc/(a+b+c−2)=am+a(q+2)/4−a q(2p+q)/(4(4m+s+p+2)).
The formula is asserted only for sufficiently large m so real quotient floor indeed stabilizes. More generally proof works for e≥1 with h+e<a(q+2)/4 and the degree/source/semigroup conditions below (and h+e≥q+1 for even shared-axis projection injectivity).

Put d=a(q+1)−2(h+e), residual per paired source before ordinary rows. At eventual floor:
- if d≥2e+1, use degree g=2e (all ordinary paired rows scaled);
- if a odd and d=2e (occurs aq≡3 mod4), use degree g=2e−1, retain one unscaled width-one corrected row per target.
Always d−g≥1 for hyperplane source-kernel embedding. Define total global count
    G'=e(s+a−1), J=h(h−1), Gtot=G'+J.
Use motif sizes n=g+1 in odd clique case, or n=(e+1)^2 in even g=2e bipartite case. If m multiple n and m≥Gtot n, the actual r tangents independent. This yields explicit infinite all-size arithmetic floors; the earlier remainder methods can remove width divisibility where applicable as in §8. This is not a claim arbitrary central AOP.

## 1. True physical odd-width source conormal, including exact dimension

Use m width-two paired blocks B_j,C_j, width-one B_0 and C0 width s+1. In each paired j put a genuine marks with actual A basis P_j, B row annihilators β_i=(1,t_{ji}) simple distinct nonzero slopes, and C marks e_j1+t_{ji}e_j2+v_{ji}. Width-one B_0 carries h old marks x_u⊗e0⊗w_u, u=1,...,h with independent A vectors x_u and independent w_u∈C0. Radial annihilators W_j dimension a, W0=ann⟨x_u⟩ dimension d0. Exact own/foreign solve from prior odd-width theorem: paired F_j values free on C0/V_j (V_j p-plane from its own slope differences) subject to B-arm conditions from old B_0 marks, and regular cross solve from invertible commutator K. F0(w_u)=0; for any paired target k, width-one foreign equations solve u+H_k v=−U(F0(C0)), u,v∈W0 where H_k simple symmetric at metric base. The map onto A has generic rank a (W0+H_k W0=A), since d0≥a/2; by paired-eigenvector witness this holds at every k on one nonempty rank open. It has ℓ0-dimensional kernel, none when a even, one when odd. Thus F0(C_k) characterized uniquely by F0(C0) plus (when odd) one free scalar t_k. All width-one solve pivot charts regular near paired commutator poles.

Add e new actual marks with common x_l,z_l∈A×C0 and B components y_j^l arbitrary, nonzero B_0 component. Paired F_j∈Hom(C0/V_j,W_j) cut by h+e actual B-arm constraints each two equations; exact balanced coordinate-pair graph witness gives rank 2(h+e) since h+e<a(q+2)/4 and q≥2 ensure 2(h+e)<a(q+1). Thus paired source dimension d. Width-one F0(C0) belongs to Hom(C0/⟨w_1,...,w_h⟩,W0), cut by e scalar new B-arm constraints; generic pure projected evaluations are independent since e≤d0(d0+q−1) (holds under displayed floor bound; d0≥a/2 and e<a q/4+1). Hence its shared dimension is ζ=d0(d0+q−1)−e. This is the EXACT solution space after old constraints and new B arms: m d paired variables, ζ width-one shared, plus m ℓ0 local width-one variables. All these ranks achieved on literal common physical parameter opens and the regular width-one solve is onto, with no hidden extra compatibility conditions.

Remaining equations from e new marks are 2em ordinary C-arm rows and G'=e(s+a−1) global C0/A rows. Each ordinary target row receives the paired commutator solve terms plus regular F0 term. The global rows use only C0 and new A test directions modulo marked x's; they do not use any local t_k. However this naive width-one old-mark specialization has h(h−1) old matrix tangent overlaps. We explicitly correct them next.

## 2. True old-width-one relation leakage (all J)

For distinct ordered u,v among the h old width-one marks, compare the actual A-arm direction x_v at mark u to the actual C-arm direction w_u at mark v. At unperturbed B0 both produce x_v⊗e0⊗w_u. Move the B vectors of the old width-one marks to e0+ε_B t_u independently, where t_u=⊕_j t_{u,j} ∈⊕ paired B_j, no B0 coordinate. The actual difference of those two tangent vectors is EXACTLY
    ε_B x_v⊗(t_u−t_v)⊗w_u.
Hence for nonzero ε_B the true tangent span contains this divided difference, whose exact nonzero direction is fixed in the unperturbed paired tensor space. Impose the additional J=h(h−1) conormal rows at the unperturbed width-one geometry
    Σ_j F_j(w_u)(x_v,t_{u,j}−t_{v,j})=0   (u≠v).
These rows use ONLY paired F_j data, no width-one F0 or its local scalars. They represent literal actual future normalized tangent directions. Once augmented span of unperturbed ordinary tangent columns plus these leakage directions has the desired independent dimension, continuity of these exact normalized columns proves the actual nearby perturbed width-one marks have at least that dimension. Thus this correction is not an extra unproved supply assumption.

The global row target is now Gtot=G'+J, consisting of all new C0/A rows and all old-width-one leakage rows. We prove its onto restriction to the true paired source residual kernels.

## 3. Source-kernel embedding and global residual response span (new and old rows)

Use the general lower commutator hyperplane lemma unchanged: a paired source X consists of actual F:C0/V→W annihilating h+e two-plane arms. The metric pole source family only uses the actual variable F(v) and is unchanged. In the even shared-axis case e+h≥q+1 kills pure-axis rows, giving injective complement projection. Since d=a(q+1)−2(h+e)>a q/2 and q≥2, d>max(a,q+1) (q2 strict d>a; if a3 and q2 still d>3); even projected dimension d>max(a−1,q+1). Thus eligible rank≥2 F (and even projections each rank≥2) are dense open. The input row families vanishing such F span its entire annihilator hyperplane in X. Because d−g≥1, choose g outgoing neighbor rows independent all vanishing any desired eligible F; perturb to simultaneously good generic other source/target ranks, continuing this distinguished kernel vector by the same pivot chart argument. Exact metric/parity edge formulas from prior lower theorem retained.

It remains to prove global RESPONSE vectors from freely varying source geometry, F∈X and its actual B components y_j^l,t_{u,j}, span ALL C^{Gtot}. This includes the old leakage rows, not merely new mark responses. Fix generic common h+e marked pairs (x_u,w_u) and (x_l,z_l) in A×C0. Distinguish old labels u and new labels l. For any V of dimension p put D=C0/V of dim q+1 and let U be the span of their h+e actual projected pure pair products. In coordinate-free source representation, the annihilator of X is exactly U+S U, since each old/new B-arm contraction gives x,Sx. For generic fixed common pairs and generic V,S, the subspaces U,SU,S²U have direct sum dimension 3(h+e), by the same cyclic triple coordinate-support witness as before: each label supported on three eigen-coordinates with invertible Vandermonde, and balanced vertex incidences ≤q+1 since 3(h+e)≤3a(q+2)/4≤a(q+1) for q≥2. The extra old A and C factors independent is a nonempty simultaneous generic open. Also the actual pair tangent at ANY one marked pair intersects U exactly in its radial line, since other h+e−1 projected pairs generically independent in its tangent quotient of dimension (a−1)q (inequality follows h+e<a(q+2)/4 and a≥3,q≥2). All are nonempty ordinary opens; fix common x,w,z generically so generic source S,V satisfies them. Symmetric S simple and S² distinct simple both valid source geometries; for even source choose aligned split/designated axes each with these same eigenvectors, as prior proof.

Suppose a covector on the Gtot global row space annihilates every source response. Write it as new δx_l,δz_l classes modulo x_l,z_l and coefficients L_uv for old ordered leakage rows. Since eligible F dense in each X it annihilates ALL F∈X for each good geometry. Vary new y_l and old t_u independently. For each new label l, choosing y=(1,0) forces its plain ordinary pair derivative T_l=δx_l⊗bar z_l+x_l⊗bar δz_l into U+SU. Testing same common data with S and S² makes T_l∈U. Pair tangent radial intersection gives δx_l proportional x_l and bar δz proportional bar z_l; generic V with quotient dim≥2 yields actual δz radial. Thus every new class zero.

For each old perturb variable t_k, collect contributions of all ordered leakage rows; choosing its B coordinate (1,0) gives the pair tensor
    T_k=(Σ_{v≠k} L_kv x_v)⊗bar w_k − x_k⊗(Σ_{u≠k} L_uk bar w_u)
in U+SU. This is exactly a tangent tensor at the old pair x_k⊗bar w_k. Test S,S² as before, conclude T_k∈U hence radial. Project its first A side modulo x_k: since bar w_k nonzero, Σ_{v≠k} L_kv x_v proportional x_k. The h old x's independent, so every L_kv=0. This for all k annihilates all J coefficients, with no assumption on dependence among projected w's. Therefore the annihilator of the response family is zero: global response vectors span Gtot exactly. This is a symbolic proof with genuine physical residual F and actual future B perturb components, not a width-dependent minor search.

By selecting Gtot independent response vectors, realize each in a distinguished source kernel in a separate motif as above, with chosen old perturb components t_{u,j} and new y values. Perturb motif parameters to good generic other rank conditions while continuing each chosen kernel F; the global determinant persists. Thus the global row restriction onto Gtot holds across Gtot motifs, additional motifs arbitrary generic. Cross motifs independent GL transforms chosen for genuine edge isolation; global rank open preserved at some transforms. This repeats the prior lower construction but with all old-leakage rows included.

## 4. Scaled ordinary rows and width-one local correction

Use clique or shared-axis motifs as in general theorem with degree g. At target choose g row combinations pairing independently with incoming genuine edge pole vectors; scale these by the actual transverse η. Regular width-one terms vanish, as do nonedge/own regular terms. Limiting scaled rows onto by each source input rank g. Kernel in paired variables direct sum true source kernels, on which all Gtot global rows (new + leakage, unscaled in η) are onto by §3. The regular width-one variables can be held zero while solving these global equations.

If g=2e, these are ALL ordinary rows. We have onto rank 2em+Gtot; no use width-one locals needed. If a odd and d=2e choose g=2e−1. This uses odd-a clique (size2e) with independent incoming g columns, and leaves one unscaled ordinary row per target. As in general odd-width ceiling, require its literal width-one t_k output vector w0k outside incoming span. This is a nonempty generic open: its regular kernel (u0k,v0k) nonzero, generic new x restriction makes output nonzero (at least one evaluation, not need full shared span), and the actual incoming odd-metric output vectors independently arbitrary via neighbor y coordinates. Thus after scaling first g rows, leave one row quotient annihilating pole residues; it has finite regular limit. The local t_k column nonzero there and appears at no other target/global/leakage rows. Solve ordinary scaled rows first, modify paired residuals to fill all global+J rows second, then fill each remaining local row by its independent t_k, regardless of unknown regular paired coefficients. Therefore full row rank 2em+Gtot also in this special residue.

All these limiting rank conclusions refer to the exact original physical row system at any actual nonzero η where paired foreign solves invertible, with legitimate invertible row changes and scalings or direct augmented rows. Nonzero rank minor persists. Now at one such fixed η, the augmented unperturbed old-width-one tangent span (including the J leakage vectors) has expected independent dimension by the count below. Finally perform the actual width-one B-vector perturbation ε_B from §2; true tangent span contains the normalized difference vectors at every nonzero ε_B and all ordinary tangent columns continuously approach unperturbed ones. A nonzero maximal minor of the augmented span persists at actual sufficiently small nonzero ε_B. This last perturbation is crucial and distinct from metric incidence and transverse pole parameters.

## 5. Exact dimension count with old overlap repaired

After old+new B-arm solves, original conormal variables dim m d + m ℓ0 + ζ as §1. Full-row rank 2em+G'+J therefore gives augmented conormal dimension
    m(d+ℓ0−2e) + ζ − G' − J.
Now ℓ0=a−2h,d=a(q+1)−2(h+e), ζ=(a−h)(a−h+q−1)−e, G'=e(s+a−1), J=h(h−1). Substitute:
    coefficient of m = aq+2a−4h−4e.
    constant = a(s+1)−(h+e)(s+a).
These are EXACTLY N−rD for b=2m+1,c=2m+1+s,D=4m+s+a,r=am+h+e. Thus augmented span dimension rD, as required; the h(h−1) old overlap count not ignored. For the stated large m and d−g≥1, target dimension compatible (global+J independent). Actual nearby B-perturbed r terms achieve rD (maximum possible), hence true floor independence.

## 6. Critical floor choice and residue check

With h=floor a/2, e eventual critical extra floor as in statement. For even a, aq divisible by4 ⇒ e=aq/4−1 and d−2e=4; aq≡2 ⇒ e=floor(aq/4), d−2e=2. Thus g=2e. For odd a and h=(a−1)/2:
    aq≡0,1,2,3 mod4 ⇒ e=floor(aq/4)+[aq≡3] (subtract no other; at mod2 the shifted integer limit is approached from below),
    d−2e=1,2,3,0 respectively.
Thus g=2e in first three and g=2e−1 in last. All h+e<a(q+2)/4. For even a≥6,q≥2, the eventual h+e≥q+1 and for all a≥3,q≥2 the scalar e≤d0(d0+q−1) as above. Every needed dimension hypothesis therefore holds for eventual critical floors.

## 7. Width arithmetic: explicit all-rank odd-b families with earlier ceiling

For odd a choose clique size n=g+1, m multiple n≥Gtot n. For even a choose bipartite size n=(e+1)^2 (g=2e), m multiple n and same reserve count. This proves a substantial odd-b lower band for ARBITRARY a and arbitrary fixed q≥2. To combine with preceding odd-b ceiling theorem, intersect these width gates with its motif divisibility gates. For each fixed a,q choose m sufficiently large multiple of one admissible ceiling motif size and lower motif size; nonempty infinite progression. Then ceiling and floor exact, all other ranks by restriction/extension. In exact-divisibility perfect cases eventual floor and ceiling differ as usual (q>0 quotient approaches limiting integer from below, not equality for large m). No claim that entire AOP proved.

## 8. Optional width remainder removal in the regular-graph / triple-axis band

For odd a with g+1≤a(a−1)/2, use prior genuine commutator edge-gradient/IFT regular graph theorem: cyclic distance1..e for g=2e on all m≥g+1, or cyclic distance1..e−1 plus antipodal on even m≥g+1 for g=2e−1. Pick Gtot distinguished vertices with disjoint neighborhoods (spacing g+1 in cyclic order for the even-degree graph; for odd degree with antipodal edges choose greedily disjoint closed neighborhoods, each selected vertex excludes at most 1+g+g(g−1)≤1+g² others, so m≥Gtot(1+g²) sufficient). Embed the independent global responses at their sources on common-metric base, then perturb to all local rank and edge-gradient opens keeping kernel vectors, choose edge flex breaking nonedges, true transverse poles. Same regular width-one correction and B0 perturb proof. Thus all sufficiently large m (even m if g odd) in this odd-a band, no further motif multiple.

For even a≥10 and e≥max(3,q+1−h), earlier three-axis complete product motifs of sizes L0=(e+1)^2,L1=3e²,L2=4e(e−1) all degree2e, gcd1. Reserve Gtot two-axis motifs to realize global+leakage responses, fill any sufficiently large remaining m by semigroup of the three sizes. All local source/target and width-one opens persist. Thus no divisibility for sufficiently large m in even a≥10, arbitrary fixed q≥2, BOTH odd-b and even-b floor/ceiling (combine prior odd-b upper theorem), subject to earlier commutator audits.

This is a general dimension lower-rank proof, not local gap extrapolation. In particular the old-width-one rank-overlap J is repaired by exact true tangent leakage rather than neglected. Still not entire central AOP or all small widths. Independent audit requested.
