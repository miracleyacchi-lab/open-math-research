# Actual generic two-conormal-frame extension (add a factor or enlarge one), with exact even-room Gale consumer below the first near-unbalanced threshold

2027-01-01. New mathematical proof candidate pending independent audit. It uses actual pure marks and actual conormal 2-planes; no universal rank-space shortcut. In odd final quotient dimension we prove strong subset spans only and explicitly DO NOT infer all-rank generic Gale from them. This is a further step into balanced interval under a precise parity condition.

## 1. Definition and theorem

Segre core X vector factors all dimensions≥2, ambient P, projective dimension G=sum(dim−1). Set H=G+2, n=P−H. StrongTwoFrame(X) means there exist n independent actual nonzero pure marks spanning S such that each true projected core tangent in W=M/S (dimH) has width G=H−2, actual 2-dimensional conormal space N_i⊂W*, and:
- some floor(H/2) distinct owners' conormal 2-planes form direct sum (dimension 2 floor(H/2));
- some ceil(H/2) distinct owners' conormal 2-planes span W*.

These two witnesses may be different, because both conditions are nonempty rank-opens on same irreducible labelled pure mark space, so generic common. By label permutation, the respective conditions hold for every fixed subset of the prescribed cardinality generically simultaneously. Smaller subsets then independent and larger subsets spanning (all finite). True width required for all owners generically. This only states subset sum ranks, not arbitrary tensor products of normal subspaces in odd H.

**Extension:** Suppose old core product X=M_core×E0, where M_core is Segre product of at least two actual factors dimensions≥2 (ambient M dimension P_M, projective g_M≥2), E0 is one distinguished actual factor of vector width d0≥1 (when d0=1 omit trivial factor, thus this can append a new actual factor). Assume StrongTwoFrame holds for this X, H0=g_M+d0+1, n0=d0 P_M−H0. Assume

    ceil(H0/2) < P_M.                                      (A)

Then enlarging THIS actual factor from E0 to E0⊕C^m, any integer m≥1, preserves StrongTwoFrame; new H'=H0+m,n'=n0+m(P_M−1). No imposed parity on H0,m. This is a literal splitting/enlargement of one factor, not fusing several.

**Global corollary for frames:** StrongTwoFrame for every core of ≥3 factors except (2,2,2) (proof §7). Base (2,2,3) and (2,2,2,2) actual finite witnesses §8. (Binary cube at n=3 sample gave pair normal sums4 but triple sum4 <H5; we need not infer a generic obstruction, simply exclude it from this stronger theorem.)

**Exact ordinary/marked consumer only when H even:** For those cores with H=G+2 even, at t ordinary + w distinguished C-axis aux, t+w=n=P−G−2, other aux0, any C≥1, expected affine rank min(PC,Cn+tG). Combined with already proved normal-frame one-step high threshold n+1=P−G−1 gives every ordinary rank expected for all C∈[floor(nG/H), n+1] (strictly further below prior near-unbalanced interval). No all-rank claim H odd from strong subset property alone; §9 states only safe regimes. This is not whole AOP or Lean.

## 2. Shared actual parameter setup and hyperplane sections

Write M for tensor ambient of M_core, old ambient M⊗E0 of dimension P0=d0 P_M. Old actual pure central marks p_i⊗z_i, i=1..n0, satisfy StrongTwoFrame, S0 independent. For each additional word v=1..m choose actual pure matrix/core p_v∈M_core and nonzero actual central label e_v^c∈E0. For d0=1, just one line. New factor E=E0⊕span(e_v). Put

    T_v^c = p_v⊗E0 + T_{p_v}^{M_core}⊗e_v^c
          ⊂ M⊗E0,

the literal affine tangent of actual old-format pure mark p_v⊗e_v^c. It has dimension g_M+d0=G0+1=H0−1, as the two summands intersect in p_v⊗e_v^c line. Require S0∩T_v^c=0. This rank-open nonempty for each v on genuine common labels: for fixed p_v⊗e_v^c, actual pure products span old ambient modulo tangent, quotient dim n0+1; choose n0 independent projected actual pure central labels. Intersect with old strong frame and all other finite nonzero opens on irreducible actual core label product. Thus restriction S0^⊥→(T_v^c)^* onto, kernel actual line K_v. Also
    Z_v := {F0∈S0^⊥ : F0(p_v⊗E0)=0}
dimension H0−d0=g_M+1≥3. Restriction onto functionals on T_v^c vanishing p_v⊗E0, dim g_M; kernel K_v. 

We shall sometimes select ≤ceil(H0/2) central owners. Their core marks p_i in M (forget E0-label) can be required independent: old central labels genuine independently varying and pure spans M, so this is nonempty open by (A). Also chosen extra p_v outside their span, possible count<P_M. Then evals of any ψ∈M^* on selected p_i freely assignable with constraint ψ(p_v)=1 (their vectors together independent). Condition (A) used ONLY for central relation or self-row witnesses below. 

For each extra word choose hyperplane F_v∈M^* through p_v, with F_v(p_i)≠0 for all central core labels and F_v(p_w)≠0 other extra words (except intended pole limits). Choose ψ_v(p_v)=1. Need actual basis of ker F_v∩ker ψ_v by P_M−2 literal pure products q_{v,j}. For g_M≥3, same exact geometric argument as arbitrary normal-frame extension SHA9b2f0602… §2: general hyperplane section smooth irreducible by Bertini (Stacks 0FD6, 0G4G), general second also since dimension≥2; reduced sections span actual linear intersections by exact hyperplane sequence and constant regular functions. Generic hyperplane through p_v good nonempty by transitive factor GL, and generic second with ψ_v(p_v)=1 good. For g_M=2 with ≥2 factors lower bound means exactly binary matrix Segre in P3: generic hyperplane through p_v smooth plane conic, generic second line cuts two distinct pure points spanning it, same conclusion. Thus generic actual F_v,ψ_v allow literal independent q basis; can impose as separate nonempty open after rank determinant witnesses, even if limiting poles not good sections.

## 3. Actual quotient chart and TRUE central/moved conormal planes

Place old central n0 marks in E0. In each new word v place P_M−2 actual pure q_{v,j}⊗e_v from section plus moved actual p_v⊗(e_v+ε e_v^c). Total n'=n0+m(P_M−1) independent radial marks (triangular decomposition), epsilon≠0 actual. Dual quotient chart consists exactly

    F0∈W0^*=S0^⊥,
    G_v=α_v F_v − ε F0(p_v⊗e_v^c) ψ_v.                (1)

Because literal q marks impose annihilation of codim2 section, moved radial imposes G_v(p_v)+εF0(p_v⊗e_v^c)=0, so ψ coefficient prescribed. H0+m parameters. Scale a_v=α_v/ε (invertible ε≠0).

At a central owner p_i⊗z_i, actual old-format tangent condition F0∈N_i (2-plane); new E-arm actual condition G_v(p_i)=0 for all v. Thus its conormal space is graph over old N_i with

    a_v = F0(p_v⊗e_v^c) ψ_v(p_i)/F_v(p_i).           (2)

True dimension2 and projected tangent G0+m. Every ordinary core arm literal.

At moved owner p_w⊗(e_w+ε e_w^c), E-arm into E0 requires F0(p_w⊗E0)=0; into every v≠w G_v(p_w)=0. Core tangent requires (G_w+εF0(-⊗e_w^c))|T_{p_w}^{M}=0; since F0(p_w⊗E0)=0 this is equivalent to F0|T_w^c being −a_w times the functional that is zero on p_w⊗E0 and equals F_w on T_{p_w}^M⊗e_w^c. Consistency because F_w(p_w)=0. Require F_w|T_{p_w}^M nonzero (generic hyperplane through pure p_w not tangent). By actual restriction surjectivity §2, possible F0 form a true 2-plane E_w^* inside Z_w, preimage of this one-dimensional restriction, with fixed kernel line K_w; a_w is a nonzero scalar linear function on E_w^*, kernel K_w. For v≠w actual E-arm then determines

    a_v = F0(p_v⊗e_v^c) ψ_v(p_w)/F_v(p_w).           (3)

Therefore moved owner's actual conormal 2-plane graph over E_w^*, exact. t=2 comes from genuine quotient dimensions not artificial source degrees. In particular F0-pair coordinates can be chosen as line K_w and lift of nonzero tangent restriction, analytic in F_w.

## 4. How to assign two-dimensional moved-plane poles into distinct new word coordinates

We describe a finite physical receiver/donor construction, to be consumed in parity cases next. Choose some moved owner words as donors (each either full plane of 2 columns or one selected vector from its plane), and assign a set of new word coordinate rows to them: two receiver rows for each full donor, one for partial. At most one designated donor may use its own row (self-row); all others receivers v assigned donor w(v)≠v, hence genuine offdiagonal denominator in (3). Two fundamental facts:

**Offdiagonal pole evaluation independence.** For every offdiagonal used receiver v assign F_v^0 generic in annihilator in M^* of two ACTUAL pure cores p_v and p_{w(v)}. Other F_v^0 (unassigned/self) generic through p_v. Require for all v:
- F_v^0(p_i)≠0 (finite central labels), F_v^0(p_u)≠0 for u≠v except assigned w(v).
- restriction to T_{p_v}^M nonzero.
- for donor w, its E_w^* (defined from F_w^0 by §3) evaluation on actual p_v⊗e_v^c over its two assigned offdiagonal receiver rows independent if full, nonzero if single partial.
These are simultaneous nonempty opens on actual product with indicated two-point constraints. Proof: choose all pure p_v distinct, generic pairwise not in each other's actual matrix/core tangents T_p^M, and no third extra/core p_i in spans of two extra p's. True M_core has at least two factors, tangent proper, pure spans, so each avoidance nonempty open. Then F_v^0 can enforce required linear eval exclusions. Even if donor w itself a pole receiver, its additional two-point vanishing F_w^0(p_{w(w)})=0 does NOT restrict its functional on T_{p_w}^M among those annihilating p_w: p_{w(w)} outside actual tangent, so extend any such tangent functional while zero on independent external vector. Without two-point constraint same freedom. Therefore E_w^*/K_w can be any nonzero line of Z_w/K_w. 

For a fixed donor actual mark p_w,e_w, each of its offdiagonal receiver marks p_v⊗e_v^c varies freely as a pure point of OLD core X outside w. Pure products span ambient; their restrictions to Z_w (dimension g_M+1≥3) span Z_w^*. Thus two receiver evals independent on Z_w generically, and nonzero on K_w generically (each). For each full donor with two receivers choose L∈Z_w whose two evals not proportional to those of K_w (possible by eval independence), so actual E_w^*=span(K_w,L) can be chosen with rank2 eval. A single receiver needs nonzero even on K_w. Because F_w restriction free under its own two-point condition, these are nonempty rank-opens on each F_w linear space, intersect other exclusions. All receiver marks and core data shared, finite intersections, no unrelated target space choices.

Set F_v(η)=F_v^0+η F_v^1 for every used offdiagonal receiver, with F_v^1 generic through p_v and F_v^1(p_{w(v)})≠0. Others choose generic F_v independent of η (or same form). Choose ψ_v generic with ψ_v(p_v)=1, ψ_v(p_{w(v)})≠0 for pole receivers. Good sections as §2 generic along η after rank witness; can take F_v^1 and ψ_v general at infinity. At each offdiagonal receiver v, multiply row a_v of quotient chart by η. In η→0 limit the central graphs (2) vanish there, all moved donors except assigned w(v) vanish there, assigned evaluation survives nonzero scalar ψ_v(p_w)/F_v^1(p_w) times F0(p_v⊗e_v^c). For true donor plane choose analytic basis K_w and one lift of varying F_w tangent restriction (nonzero at limit), so these are legitimate simultaneous rank-minor column limits. Thus for any two rows assigned same full donor rank2 block, and single row assigned partial donor choose one vector with nonzero eval. No O(η^-2) or other poles, because chart direct formula denominators only intended.

**Single-donor self row (needed for m=1,2,3).** When one full donor w has two assigned rows but cannot avoid itself, use its own row w and one offdiagonal v; if one partial self donor use own row only. In own row a_w is actual nonzero functional of E_w^*, kernel K_w. Choose ψ_w(p_i)=0 for selected central labels, allowed by (A) and independence p_w with selected cores; then own row central graphs vanish identically. Offdiagonal eval nonzero on K_w by pure-span generic open, so self row plus one pole receiver forms independent 2×2 on full donor, or own alone nonzero partial direction. We only use own row when ONE donor, no cross moved spill into self row. A chosen ψ rank witness vanishing selected evals needn't itself give good section: determinant nonempty open on full affine ψ(p_w)=1 space, intersect good sections afterward, preserving rank. For pole rows multiplying η removes all other entries; self row not scaled. Thus selected receiver rows have full rank on chosen moved columns and limiting zero on all selected central columns. No use of arbitrary independently supplied conormal maps.

## 5. Exact parity cases for strong subset property

Write H0=2a+δ, m=2b+e with δ,e∈{0,1}. Old strong frame provides a independent central 2-planes; when δ=1, a+1 central planes span H0, have exactly one scalar relation among their 2a+2 source coordinates. When δ=0 a already full.

**Assign receiver rows offdiagonal whenever ≥2 donors.** For b full donors needing 2b receiver rows, select b donor words and b other receiver words, all distinct among desired used rows. Assign cyclically each donor to another donor-index row (derangement; b≥2) and one of other rows. For b+1 donors with one partial (total2b+1 rows), cyclically assign one different donor-index row to each; give extra b non-donor rows to all full donors. If only one full donor and 2 receivers, use self+other per §4. If only one partial and one receiver use self. These exhaust m cases, all counts fit unused rows.

For each desired independence or spanning witness, choose central labels and moved owners as follows:
- δ=0,e=0: a central groups full basis and b full moved groups, using all 2b new receiver rows. Project central coordinate part onto full H0; after scaling receivers, block lower-left zero and moved pivots independent. Thus a+b groups independent and spanning H'.
- δ=0,e=1: independence of floor a+b groups uses a central basis and b full moved with 2b receiver rows (ignore one). Spanning with ceil a+b+1 groups uses a central basis, b full moved and one partial moved direction for remaining row, all m receiver rows. If b=0 (m=1), single partial self as above. Full rank H' using selected basis vectors of these actual conormal groups.
- δ=1,e=0: independence of floor a+b uses a independent central groups (dim H0−1) and b full moved with all m receiver rows; choose H0−1 independent central coordinate rows. Spanning of ceil a+b+1 uses a+1 central groups (choose H0 of their spanning vectors basis) and b full moved; same receiver pivots. 
- δ=1,e=1: H' even 2(a+b+1). Need a+1 central groups (2a+2 source columns, H0 core rank with ONE relation), b full moved groups (2b columns), 2b used receiver rows plus one leftover receiver v0. Choose v0 not donor and unassigned; if m=1 b=0 no donors. Handle all moved groups and used rows as above (rank2b limiting and zero central). For the ONE nonzero central relation write Σ_{i selected} F_i=0 with F_i∈N_i not all zero. In leftover receiver row (unscaled/unassigned, no poles), its actual graph value by (2) is

    Σ_i F_i(p_v0⊗e_v0^c) ψ_v0(p_i) / F_v0(p_i).     (†)

Choose p_v0,e_v0^c generic so at least one nonzero F_i has nonzero value (genuine pure spans); p_v0 outside span selected central matrix/core p_i by (A). Choose F_v0 through p_v0 avoid all central p_i eval zero. Then independent affine evaluations ψ_v0(p_i) with ψ_v0(p_v0)=1 make (†) nonzero nonempty open. Intersect good sections. Thus central H0+1 columns together truly independent in central coordinates and this leftover new row; selected relation no longer kernel. Combined moved pivots from scaled rows give full H'. Even if moved donors spill into leftover row, block lower-left zero on all central selected columns in used receiver rows, so determinant factors and spill harmless. This is not assuming independent arbitrary compensation.

These cases produce actual rank-open witness for both cardinalities, perhaps different label subsets/parameters, with actual selected central/moved conormal dimensions2. The quotient charts and coefficient limits are rational/analytic for selected actual data; invertible limit of scaled matrix implies some finite nonzero η actual determinant, then choose ψ and F good sections with same open rank, choose literal q basis. All actual radial labels independent from §3. For any nonselected owner, true generic projected width G'=H'−2 is separate nonempty open: fix actual pure point, its true tangent width G'+1, n'−1 other pure marks independent generically modulo it since quotient dim n'+1, actual pure span. Intersect with selected witnesses and use label permutation to get every required subset on generic common tuple. This proves StrongTwoFrame extension, all parity cases, no restriction on m.

## 6. Dependency on actual hyperplane choices and physical nature

All true derivative/row operations above are on explicit conormal coordinates of actual affine tangent (ordinary contributes core tangent at its actual last vector plus whole last-arm). The η poles come from actual denominator F_v(p_w), not arbitrary matrix entry. Section-good choice not assumed at F_v^0 singular limit; nonzero determinant obtained on actual F,ψ parameter product and intersect literal section existence nonempty open. All core labels p_v, central actual p_i,z_i, e_v^c individually in true factors; no general Grassmann substitute. Section linear span proof is same base source §2 (Bertini plus exact sequence); matrix case g_M2 explicitly two pure points. Nonzero pivot charts analytic/rescaling preserve exact generic rank. 

## 7. Apply to all core dimensions ≥3 except binary cube

Base cores (2,2,3), G4,H6,n6, and (2,2,2,2), G4,H6,n10, fixed actual strong-frame witnesses §8. 
- For any core with at least four factors, start latter binary base, append every additional binary factor using extension d0=1,m=1 (old M all previous factors, g_M≥4). Then enlarge each factor once from actual width2 to requested dimension if >2 (extension d0=2,m=dim−2). For all such enlargements M has ≥2 nontrivial factors; P_M=product dims≥g_M+2 via expansion of ∏(1+(dim−1)). H0=g_M+3; ceil(H0/2)≤g_M+1<P_M. For d0=1 same inequality easier.
- For exactly three core factors with at least one dimension≥3, start (2,2,3), assign width3 to one of the requested ≥3 factors, enlarge each width2 or3 at most once (or skip). M has two nontrivial factors g_M≥2; for d0=3, H0=g_M+4, ceil(H0/2)≤g_M+1<P_M (g_M≥2); width2 as above. Thus condition (A) always. 
Exactly binary cube excluded; not claimed. No fixed order bound, no serial proof by small size scans; two finite bases and uniform dimension enlargement includes arbitrary min and aspect.

## 8. Base actual witnesses

Two fixed genuine small labelled pure rosters for core (2,2,3) and (2,2,2,2), n6,n10, respectively. Direct actual radial and tangent annihilator equations over GF1009 verify radial rank n, each actual conormal dim2, and every triple of owners' conormals rank6=H. This proves both strong properties (H even6). Exact modular pivot minors lift to rationals for integral factor labels, including rational conormal basis with chosen pivots reducing to modular ones. On generic actual labels, all required ranks persist, no finite field extrapolation. Raw input and exact verifier below; no duplicate rank calculations of previously accepted ordinary seeds.

## 9. Exact even-H consumer, safe odd scope, and stronger near-boundary interval

Given StrongTwoFrame core, total actual t ordinary+w distinguished C-axis aux=n=P−H (other aux zero). Quotient common radial C⊗S dimCn, true remaining t owner U_i widthG=H−2. If C≥t choose independent actual last labels, raw independent. If C<t set K=t−C, choose true last matrix Z full row rank with kernel basis g (t×K), residual relation represented by v_a∈W, u_i=Σ g_ia v_a. Each conormal 2-plane provides two actual equations on v, row space g_i⊗N_i. All selected normals in same actual W as StrongTwoFrame. 

If H even=2a, assign actual g_i coordinate vectors. If t≤Ka, partition t into K nonempty blocks each≤a (K≤t); each group's true conormal subspaces direct by strong property, total 2t independent rows. If t≥Ka, assign a distinct labels to each of K coordinate blocks, each spans H, row rank KH. These actual g matrices full column rank, genuinely realized as kernel of full rank last labels Z by linear quotient, generic nonzero z_i open. Thus equation rank min(2t,KH), residual J rank=tG−max(0,KH−2t)=min(tG,CH). Add Cn ⇒ exact marked min(PC,Cn+tG). 

If H odd=2a+1, the same grouping safely proves FULL if t≤Ka (2t independent equations imply J onto CH) and INDEPENDENT if t≥K(a+1) (each group spans H so J kernel zero), or C≥t trivial. In-between the two group sizes do NOT prove generic mixed-rank. Subspace span conditions alone may suffer shared compression; pair visibility of residual quotient lines on extra normal plane not established here. Do not count odd H as complete.

For ordinary t=n with H even, C0=floor(nG/H), C1=ceil(nG/H), r=n+1 previous frame threshold. At C0 perfect complete by rank at n and monotonic. If C0 nonperfect, K=n−C0=ceil(n/a), raw excess at n is KH−2n positive <H, actually even≤H−2, smaller than decrement C0+G≥H−1. Thus n true upper, n−1 lower needed. Enforce u_i=0 for one actual owner i on Gale kernel: choose g_i=e_K, a distinct other labels each on K−1 coordinate groups (n−1≥(K−1)a), each group's normals span H, so no kernel remains. Hence actual raw independence of n−1 after deleting this point (independence already in full S quotient, restoring its radial cannot hurt), as earlier q1 consumer. Then both criticals at C0 expected. 

For integer C≥C1 up to floor(rG/(G+1)), ordinary n independent because C≥nG/H; ordinary r=n+1 full by previous normal-frame threshold theorem (raw≥ambient at C≤floor(rG/(G+1))). Thus actual lower/upper neighboring counts n,n+1 (or perfect equality) and every ordinary rank by subset/append. Previous normal-frame theorem gives all-rank from floor(rG/(G+1)) through r. Combined new interval for H even starts floor(nG/(G+2)) and ends r. Indeed the old/new real thresholds differ by G(n+G+2)/((G+1)(G+2))>1 here (n≥H/2 and G≥3), so floor endpoints shift by at least one. This is strictly balanced-direction progress on the same arbitrary order formats for which core sum G even (H even), with all minimum dimensions allowed except one excluded binary cube. In H odd stay with previously proved q1 interval + safe mixed conditions. Complete unrestricted AOP remains open.

### Fixed raw labels
```json
[{"dims":[2,2,3],"marks":[[[251,254],[475,233],[228,347,936]],[[320,876],[982,756],[294,346,503]],[[621,154],[401,701],[665,168,693]],[[791,926],[354,13],[570,897,519]],[[2,607],[103,844],[770,489,868]],[[161,900],[14,233],[49,83,987]]]},{"dims":[2,2,2,2],"marks":[[[251,254],[475,233],[228,347],[936,320]],[[876,982],[756,294],[346,503],[621,154]],[[401,701],[665,168],[693,791],[926,354]],[[13,570],[897,519],[2,607],[103,844]],[[770,489],[868,161],[900,14],[233,49]],[[83,987],[460,540],[87,562],[447,17]],[[212,417],[670,529],[730,819],[942,597]],[[618,744],[149,432],[271,271],[745,499]],[[166,418],[772,950],[179,657],[978,706]],[[57,860],[9,795],[644,504],[165,461]]]}]
```

Generator actual receipt:
```
PASS [2, 2, 3] 6 6 basis blocks 20
PASS [2, 2, 2, 2] 10 6 basis blocks 120
```

### Independent direct physical raw verifier (no RNG)
```python
import json,itertools,math
W=json.loads('''[{"dims":[2,2,3],"marks":[[[251,254],[475,233],[228,347,936]],[[320,876],[982,756],[294,346,503]],[[621,154],[401,701],[665,168,693]],[[791,926],[354,13],[570,897,519]],[[2,607],[103,844],[770,489,868]],[[161,900],[14,233],[49,83,987]]]},{"dims":[2,2,2,2],"marks":[[[251,254],[475,233],[228,347],[936,320]],[[876,982],[756,294],[346,503],[621,154]],[[401,701],[665,168],[693,791],[926,354]],[[13,570],[897,519],[2,607],[103,844]],[[770,489],[868,161],[900,14],[233,49]],[[83,987],[460,540],[87,562],[447,17]],[[212,417],[670,529],[730,819],[942,597]],[[618,744],[149,432],[271,271],[745,499]],[[166,418],[772,950],[179,657],[978,706]],[[57,860],[9,795],[644,504],[165,461]]]}]''');p=1009
def rows_reduced(A):
    A=[[x%p for x in row] for row in A];n=len(A);m=len(A[0]);pv=[];k=0
    for j in range(m):
        b=next((i for i in range(k,n) if A[i][j]),None)
        if b is None:continue
        A[k],A[b]=A[b],A[k];v=pow(A[k][j],p-2,p)
        A[k]=[v*x%p for x in A[k]]
        for i in range(n):
            if i!=k and A[i][j]:
                v=A[i][j];A[i]=[(x-v*y)%p for x,y in zip(A[i],A[k])]
        pv.append(j);k+=1
        if k==n:break
    return A,pv
for sample in W:
    dims=sample['dims'];marks=sample['marks'];P=math.prod(dims);G=sum(d-1 for d in dims);H=G+2;n=P-H
    coords=list(itertools.product(*[range(d) for d in dims]))
    rad=[[math.prod(v[a] for v,a in zip(q,c))%p for c in coords] for q in marks]
    assert len(rows_reduced(rad)[1])==n
    normals=[]
    for q in marks:
        mat=[r[:] for r in rad]
        for j,d in enumerate(dims):
            for i in range(d):
                vec=[v[:]for v in q];vec[j]=[int(a==i) for a in range(d)]
                mat.append([math.prod(v[a] for v,a in zip(vec,c))%p for c in coords])
        R,piv=rows_reduced(mat);fr=[a for a in range(P) if a not in piv];assert len(fr)==2
        N=[]
        for f in fr:
            F=[0]*P;F[f]=1
            for i,j in enumerate(piv):F[j]=-R[i][f]%p
            assert all(sum(x*y for x,y in zip(row,F))%p==0 for row in mat)
            N.append(F)
        normals.append(N)
    checks=0
    for J in itertools.combinations(range(n),H//2):
        A=sum((normals[i]for i in J),[])
        assert len(rows_reduced(A)[1])==H
        checks+=1
    print('PASS raw actual double-frame',tuple(dims),'n',n,'H',H,'basis blocks',checks)
print('PASS 2/2 bases')
```
Actual exit0:
```
PASS raw actual double-frame (2, 2, 3) n 6 H 6 basis blocks 20
PASS raw actual double-frame (2, 2, 2, 2) n 10 H 6 basis blocks 120
PASS 2/2 bases
```

### Original witness generator (no need repeat)
```python
import itertools,random,math,json
p=1009
rng=random.Random(202701012)
def rr(M):
 a=[[x%p for x in row] for row in M];m=len(a[0]);j=0;pv=[]
 for k in range(m):
  b=next((i for i in range(j,len(a)) if a[i][k]),None)
  if b is None:continue
  a[b],a[j]=a[j],a[b];iv=pow(a[j][k],-1,p);a[j]=[iv*x%p for x in a[j]]
  for i in range(len(a)):
   if i!=j and a[i][k]:
    u=a[i][k];a[i]=[(x-u*y)%p for x,y in zip(a[i],a[j])]
  pv.append(k);j+=1
  if j==len(a):break
 return a,pv
def null(M):
 a,pv=rr(M);m=len(a[0]);out=[]
 for f in range(m):
  if f in pv:continue
  z=[0]*m;z[f]=1
  for i,j in enumerate(pv):z[j]=-a[i][f]%p
  out.append(z)
 return out

def witness(dims):
 P=math.prod(dims);G=sum(d-1 for d in dims);H=G+2;n=P-H
 rng=random.Random(202701012)
 marks=[[[rng.randrange(1,p) for _ in range(d)]for d in dims]for i in range(n)]
 coords=list(itertools.product(*[range(d) for d in dims]))
 rad=[[math.prod(v[a] for v,a in zip(mark,c))%p for c in coords]for mark in marks]
 assert len(rr(rad)[1])==n
 planes=[]
 for mark in marks:
  mat=[row[:]for row in rad]
  for j,d in enumerate(dims):
   for a in range(d):
    vec=[f[:]for f in mark];vec[j]=[int(i==a)for i in range(d)]
    mat.append([math.prod(v[a] for v,a in zip(vec,c))%p for c in coords])
  N=null(mat);assert len(N)==2;planes.append(N)
 assert all(len(rr(sum((planes[i] for i in I),[]))[1])==H for I in itertools.combinations(range(n),H//2))
 print('PASS',dims,n,H,'basis blocks',math.comb(n,H//2))
 return {'dims':dims,'marks':marks}
W=[witness([2,2,3]),witness([2,2,2,2])]
print('RAW_JSON='+json.dumps(W,separators=(',',':')))
```
