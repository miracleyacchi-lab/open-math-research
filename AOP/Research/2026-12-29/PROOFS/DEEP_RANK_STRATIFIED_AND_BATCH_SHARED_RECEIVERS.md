# Deep H3 reuse: rank-one-free shared receivers beyond full Hom capacity

Status: mathematical proof building on original actual multiple-cut receiver dominance, plus exact two-orientation Gale protocols from AOP-2-Deep-Friedland-Fractional-Gale-Both-Orientations.md. No Lean, no complete AOP claim or literature-priority claim.

## Stronger gate

Keep the deep fractional setup 5≤a≤b,2≤d≤b−2,S=a+b−2,D=S+d,r=ab−D,D=l d+e with 2≤e<d, d−e=q e+h, 0≤h<e. Replace its hypothesis e h≤l by
    h=0, or e+h≤l+1.
Keep e≤min(a−3,b−d−1) and l+1+(q+[h>0])l≤b. Then the affine secant at this fixed r has expected dimension for EVERY c. The unchanged proof solves all arithmetic except the shared residual blocks; here is an exact substitute for full Hom control there.

## One shared edge with no invisible rank-one pair

A source relation space U dimension d−e has l+1 components; any l of their maps A_i:U→V have images in pairwise independent summands N_i and each A_i is injective. After q dedicated receivers choose the remaining R⊂U dim h. For any nonzero v∈R the l selected vectors A_i(v) are therefore linearly independent. Let P:V→C^e be a candidate quotient receiver, temporarily general. For each fixed pair ([v],[λ]) in P(R)×P((C^e)^*) the conditions
    λ P A_i(v) = 0   for i=1,...,l
are l independent linear conditions on Hom(V,C^e). Indeed compose P with nonzero λ, obtaining all linear forms on V, and use independent A_i(v). The incidence of such vanishing pairs has dimension at most dim Hom(V,C^e)−l+(h−1)+(e−1), strictly below dim Hom under e+h≤l+1. Its projection is closed since both projective factors are proper. Hence there is a dense open of surjective P with no such pair. The condition is invariant by quotient basis change; it is a condition on a generic receiver e-quotient, not an assumption of freely chosen actual entries. The original H3 receiver dominance realizes this open for the actual shared receiver with the source and q dedicated groups, using at most l+1+(q+1)l≤b genuine selected cuts. The property is an open condition on ordinary actual radial factors, either by the same projective incidence on local kernel/quotient charts or by pulling back the closed rank-one-intersection condition. Product of nonempty opens gives it simultaneously for every source/shared edge with all radial pairs shared.

Equivalently, for every v≠0 in R, the vectors P A_i(v) span C^e; and for every λ≠0, the functionals λ P A_i span R*. Both statements are exactly the absence of the same nonzero pair. The family of maps span_i(P A_i) may have dimension only l, much less than eh, so this genuinely removes the full Hom requirement.

## Joint shared rank in both orientations

For f sources and w shared receivers, allow actual scalar Gale coefficients independently on every source/shared receiver edge as in the original construction. The residual linear map has domain ⊕_{sources}R of dimension f h and codomain ⊕_{receivers}C^e of dimension w e. For any fixed nonzero domain vector tuple, choose an active source. In each receiver, its coefficients on that source alone vary the output onto C^e by the uniform edge property. The equations for distinct receivers involve disjoint coefficients, so the subset of their coefficient space forcing this fixed vector to zero has codimension w e. Projectivizing all domain vectors (dimension f h−1) and comparing incidence dimensions proves a generic map is injective whenever w e≥f h. Dually, for any nonzero dual receiver tuple choose an active receiver. The coefficients in each source towards that receiver vary the dual output onto R*, independently for different sources. The analogous comparison proves a generic map is surjective whenever f h≥w e. These are rank-minor existence assertions about the actual shared equations; no unrelated quotient maps are populated. All gauge rows have independent own groups. Applying the prior dedicated/shared arithmetic in either orientation proves the theorem. If h=0 no shared stage is needed and no extra inequality is required.

## Explicit deeper families with adjacent fixed ranks, new relative to the full Hom gate

Let l≥4, let e=l−1, h=2, and choose any a≥l+2 and integer z≥a. Set
    d=(l−1)z+2,
    S=(l−1)d+(l−1),
    b=S−a+2=(l−1)^2z+3(l−1)+2−a,
    D=S+d=l d+(l−1),   r=ab−D.
Then d−e=(z−1)e+2 so the stated h is exact. We have b≥3a−2, 2≤d≤b−2, a−3≥e, and b−d−1≥e by the formulas and z≥a. Also l+1+(q+1)l=l+1+zl≤b because (l−1)^2≥l and z≥a. Finally e+h=l+1 exactly but e h=2l−2>l, so the old full Hom gate does not yield this result. The present theorem gives expected rank at r; the adjacent r−1 has D+1=l(d+1) and d+1≤b−2, so the e=0 graph grouping gives expected rank there. Hence all ranks are expected at every integer
    ceil((r−1)S/(D+1)) ≤ c ≤ floor(r S/D).
Here lower endpoint before ceiling equals (1−1/l)ab−S greater than b (a≥l+2,l≥4,b≥3a−2). The upper endpoint is strictly below r≤(a−1)(b−1). Real interval length is abS/[D(D+1)] > ((l−1)/l)^2 ab/S > (3/4)((l−1)/l)^2 a >1 (S≤4b/3 and a≥6). Thus this is a nonempty genuinely interior infinite family, center ((1−1/l)a−1)b as b grows at fixed a,l. It may overlap other earlier rank results; only the proof and enlarged gate relative to the stated original shared-Hom route are claimed.
## Stronger determinantal-stratification gate: h=0 or e≤l is sufficient

The earlier rank-one-free test e+h≤l+1 is unnecessary. Keep h<e and assume e≤l when h>0. For a single actual source-to-shared edge the same genuine quotient dominance provides the following open conditions in its residual R of dimension h and its receiver quotient of dimension e:
* In P(R), the locus where span_i(P A_i(v)) has rank ≤e−k has codimension ≥C_k=k(l−e+k), for 1≤k≤e.
* In P((C^e)^*), the locus where span_i(λ P A_i) has rank ≤h−t has codimension ≥C'_t=t(l−h+t), for 1≤t≤h.
The bounds use the l selected components (we may set the coefficient of the other source component to zero on shared edges). To prove the first, for fixed nonzero v the coefficient map P↦(P A_i(v))_i onto e×l matrices is surjective because A_i(v) are independent. Its inverse image of the indicated determinantal locus has codimension C_k. Projective incidence over [v] and generic fiber dimension give the bound. To prove the second, for fixed λ≠0, the map P↦(λ P A_i)_i onto l×h matrices is surjective since A_i(R) lie in a direct sum and each A_i is injective. The same argument gives C'_t. A negative predicted locus dimension means it is empty. The dimension bounds are open conditions by upper semicontinuity of fibers of the projective incidence; they are invariant under quotient basis, so original actual receiver dominance provides a genuine witness within the one-shared-receiver cut budget, like above. Apply this separately to each edge and intersect the finitely many opens. The subspaces and coefficients for all edges then come from one actual radial tuple.

For injectivity let w e≥f h, and stratify nonzero source tuples by support size s and maximum deficit k among the ranks of the *combined* coefficient response in any one shared receiver. Fix a receiver attaining k. Every active v in every source then lies in that edge's rank-drop locus, since the combined response span contains every individual source response span. For k>0 the projective source tuple stratum has dimension at most s(h−C_k)−1 (add the s−1 relative scales); for k=0 the same bound holds with C_0=0. The fixed tuple imposes codimension ≥w(e−k) in the actual shared coefficient parameters, since each receiver occupies a disjoint collection and each combined rank is at least e−k by maximality of k. Now C_k≥h k/e because l≥e and h<e, and therefore
    w(e−k) ≥ f h (1−k/e) ≥ s h (1−k/e) ≥ s(h−C_k).
Thus all strata have incidence dimension strictly below the coefficient space. The union is finite in supports and witness receivers, proving a generic injection.

For surjectivity let f h≥w e and stratify nonzero dual receiver tuples by s active receivers and maximum deficit t among ranks of combined dual responses in the sources. A witnessing source puts every active λ in its individual dual rank-drop stratum, giving dimension ≤s(e−C'_t)−1 (C'_0=0). Actual coefficient equations have codimension ≥f(h−t) in disjoint source coefficient groups. Since l≥e>h, we have l−h+1≥e−h+1≥e/h; the last inequality is equivalent to (h−1)(e−h)≥0. Hence C'_t≥e t/h and
    f(h−t) ≥ w e (1−t/h) ≥ s e (1−t/h) ≥ s(e−C'_t).
This also excludes all dual incidence strata generically, proving surjectivity. Notice that neither proof asserts full Hom span or even maximal response for every single projective v. The dimension penalty of the exceptional v/λ loci is what replaces such an assertion. The deep fractional theorem therefore holds for all c when h=0 or e≤l under the original receiver-dominance and cut-budget hypotheses.

The explicit adjacent-rank family may now take e=l−1 and any 2≤h≤l−2 for which h(l−1)>l (for l≥4 this holds for h≥2). Set d=(l−1)z+h, S=(l−1)(d+1), and b=S−a+2 with a≥l+2,z≥a. All prior arithmetic remains, because the cut budget is l+1+zl and larger h only increases b and b−d. The adjacency D+1=l(d+1) remains exact. Choices h≥3 also violate e+h≤l+1, so they use this genuinely stronger gate.

## One-sided additional gate when e>l

The surjective Gale argument uses only the dual stratification: it remains valid for e>l whenever h≤l and h(l−h+1)≥e, since then C'_t≥e t/h. This proves expected rank on the subabundant side under those hypotheses, without claiming the ceiling or all c at that rank. If h=0 both orientations still have no shared stage.

Conversely for e>l a sufficient injective shared-row budget is w l≥f h (rather than the smaller dimension-only w e≥f h). In a combined-response stratum with maximum deficit k≤e−l, every coefficient constraint rank is at least l, giving the comparison directly. If k=e−l+u with u>0, the same fixed-vector determinantal count gives C_k=(e−l+u)u≥h u/l because h<e and l(e−l+1)≥e−1. Thus w(e−k)=w(l−u)≥f h(1−u/l)≥s(h−C_k), and the earlier incidence proof applies. This certifies only rows with the stated extra slack and does not close e>l on the perfect boundary.

## Exact spot checks and arithmetic scope, not novelty counts

GF(251) deterministic actual radial Gale replay (same seed 901 RNG, ns, rr and tensor helpers as AOP-2-Arbitrary-d-Physical-Exact-Replay.md) gives:
* (a,b,c;r)=(6,9,26;36): D=18,d=5,k=10, all normals dim5, Gale rank180, affine1404 (perfect). Here l=e=3,h=2, so both eh≤l and e+h≤l+1 fail but e≤l passes.
* (7,17,72;91): D=28,d=6,k=19, all normals dim6, Gale rank532, affine8554 expected.
* (7,17,72;92): D=27,d=5,k=20, all normals dim5, Gale rank460, affine8568 expected.

~~~python
def exact(a,b,c,r,expected_gale,expected_affine):
    ran=rng(901)
    def v(n): return [next(ran) for _ in range(n)]
    k=r-c
    marks=[(v(a),v(b),v(k)) for _ in range(r)]
    A,B=std(a),std(b)
    W=ns([tensor(x,y) for x,y,g in marks],a*b)
    D=len(W); d=D-a-b+2
    assert D==a*b-r and len(rr([g for x,y,g in marks],k)[1])==k
    rows=[]
    for x,y,g in marks:
        T=[tensor(t,y) for t in A]+[tensor(x,t) for t in B]
        N=ns([[dot(t,h) for h in W] for t in T],D)
        assert len(N)==d
        rows.extend(tensor(u,g) for u in N)
    got=len(rr(rows,D*k)[1])
    assert got==expected_gale and a*b*c-r*d+got==expected_affine
    assert expected_affine==min(a*b*c,r*(a+b+c-2))
exact(6,9,26,36,180,1404)
exact(7,17,72,91,532,8554)
exact(7,17,72,92,460,8568)
~~~

In the bounded arithmetic window 5≤a≤30, a≤b≤100, b<c<(a−1)(b−1), there are 1,904,240 triples. For which both critical ranks meet one of the common fixed-rank gates (including e=0), the full-Hom, rank-one-free and stratified gates respectively cover 115,189, 140,496 and 157,137 triples. The 41,948 additional arithmetic certificates against the first gate, including 16,641 beyond the second, are gate differences only, not claims of previously unsolved formats or a progress percentage for AOP. All three include both orientations once the gate is met. Reproduction:
~~~python
def gate(a,b,r,mode):
    D=a*b-r; d=D-(a+b-2)
    if not 2<=d<=b-2: return False
    l,e=divmod(D,d)
    if e==0: return True
    if e<2 or e>min(a-3,b-d-1): return False
    q,h=divmod(d-e,e)
    if l+1+(q+(h>0))*l>b: return False
    return [e*h<=l, h==0 or e+h<=l+1, h==0 or e<=l][mode]
counts=[0]*3; total=0
for a in range(5,31):
    for b in range(a,101):
        for c in range(b+1,(a-1)*(b-1)):
            total+=1
            num=a*b*c; den=a+b+c-2
            lo=num//den; hi=(num+den-1)//den
            for m in range(3): counts[m]+=gate(a,b,lo,m) and gate(a,b,hi,m)
assert (total,counts)==(1904240,[115189,140496,157137])
~~~

## Second all-c cure, also for e>l: genuine jointly dominant small batches

For h>0 put u0=gcd(e,h), f0=e/u0, w0=h/u0. Keep the original hypotheses e≤min(a−3,b−d−1), 2≤e<d, but neither e≤l nor e h≤l is needed if
    f0≤l and f0(l+1+q l)+w0 l≤b.
In one actual multiple-cut graph witness, place any f'≤f0 source groups with q dedicated receivers per source, and any w'≤w0 shared receivers. This uses exactly the bounded number of genuine labels in the inequality. Pick sources and dedicated cuts on their required ranks. In the original common V, pick one component map A_1 for each source. Their images of the h-dimensional residuals lie in f' disjoint selected N_i. These N_i sum directly generically since f'≤l; Hall–Rado supplies this rank open in the same independent-cut source parameters. Thus ⊕ A_1(R) embeds as a single f'h-plane in V. The w' shared receiver cut groups have independently dominant e-quotients in the same coordinates, even with the fixed good source and dedicated cuts. A general restriction of these quotient maps on the f'h-plane therefore gives a stacked map of rank min(f'h,w'e): take unrestricted general maps P_j:V→C^e, whose restrictions on a subspace are independent freely variable matrices; impose full rank of each P_j and the stacked rank as simultaneous nonempty opens. Basis invariance transfers to general quotient planes and then actual cuts. Only coefficient one for the distinguished A_1 and zero on other components in each source-to-shared row is needed. This is an exact physical statement on a local cut graph witness, so each local rank persists as a nonempty open on unrestricted common radial factors.

For injection slice the f residual sources into blocks of f0 and a remainder, allocating w0 shared receivers to each full block and ceil(f'h/e)≤w0 to the remainder. The minimal total is ceil(f h/e), allowed by the original dimension inequality; extra receiver quotients need no off-diagonal coefficients. For surjection slice the w receivers into blocks of w0 and a remainder, using f0 sources each and ceil(w'e/h)≤f0 for the remainder; the total ≤f by dimension. The original q dedicated control remains in either allocation. Joint nonempty opens across all actual batches give global maximal rank. Unlike the e≤l stratification, this jointly dominant proof needs more selected cuts per witness, but treats e≫l where the ratio e/h is small enough. No rank-one response condition on an individual edge is asserted.

Explicit deep window beyond the e≤l gate: choose l≥3, a≥2l+3, q≥a with q+1 divisible by l+1. Put e=2l, h=l, d=(2q+3)l, S=(l−1)d+2l, b=S−a+2, D=S+d, r=ab−D. Then d−e=q e+h, u=min(a−3,b−d−1)≥e and 2≤d≤b−2. We have f0=2,w0=1, so the shared-batch budget is (2q+3)l+2=d+2≤b. The earlier e≤l and h(l−h+1)≥e gates both fail. At r−1 use d′=d+1,D′=D+1=l d′+e′ with e′=l+1 and h′=0 because d′−e′=(2q+2)l is divisible by l+1. The inherited dedicated-only theorem applies: u′≥e′, q′=(d′−e′)/e′≤2q+2, and its budget l+1+q′l≤d+1≤b. Thus both adjacent ranks are exact for every c. All ranks are exact in the sorted interval ceil((r−1)S/(D+1))≤c≤floor(rS/D) as before. Its width >((l−1)/l)^2 ab/S>1 because D+1<lS/(l−1), b≥3a−2, a≥2l+3. The lower point exceeds b; the upper lies below r, which is at most the strict critical seam. This is a linearly deep family, not a bounded edge test. It is a comparison of sufficient mathematical gates only.

## Residual-plane dominance removes the f0≤l small-batch restriction

In the previous small-batch theorem one can replace f0≤l by f0 h≤D. For a source single out its first cut d-plane N_0⊂T_0, allowed to vary independently. The other l cuts sum directly to a dominant codimension-e subspace W⊂V by the original receiver dominance theorem. The first component projection of its source relation U identifies U with N_0∩W, a dominant (d−e)-plane in N_0: every prescribed such plane is the kernel of some onto linear map N_0→C^e and that map extends to a quotient of V. This only needs dominance. The q dedicated quotient cuts vary independently of W and N_0 and each restricts generally on N_0∩W. Their joint kernel is therefore a dominant h-plane there. Varying N_0 as a generic cut in T_0 and W as above makes that projected residual plane dominant in Gr(h,T_0). Sources use disjoint physical cut groups, so these independent plane dominances occur in the same common graph coordinates. By the original enlarged sums dim Σ_{i∈I}T_i=min(D,(d+u)|I|), h independent choices per T_i for all f'≤f0 designated first labels exist by linear Hall–Rado when f0 h≤D. Hence their actual projected residual images are direct on a nonempty open. This is the only place f0≤l was previously used. Now the shared quotient maps can again be chosen jointly dominant after these source cuts, and the same exact rectangular rank and remainder argument goes through within the unchanged total cut budget. It is a proof of dominance of h-plane residuals, not a claim of arbitrary or independent placement of full physical d-plane normals outside their enlarged T_i.
