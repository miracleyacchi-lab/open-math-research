# True radial-to-row relation transfer for strict high marked donor, including tight balanced loss

New paper-level actual mixed-source lemma of arbitrary donor split width d. It avoids identification of split marks or ordinary pure core labels, so unlike ordinary paired-label repair it can consume even κ=1 true donor surplus. The lemma applies to arbitrary fixed dimensions/profile satisfying the stated high-row gate and a genuine receiving-fiber rank test. A general marked family then closes both subcritical and supercritical counts, and gives perfect cases with arbitrarily large dimensions, including loss1. This is about marked profiles, not an all-ordinary AOP or Lean theorem.

Dependency: CP0886 exact arbitrary-width high-row/column evaluator and actual contraction proof, source PROOF SHA256 12cbd4bf3f3389eb0f208bc113b4029f0ea3a9243334bbbcd5661f1c7ea5fd8c. Only that mathematical exact rank formula and its true conormal conclusion are consumed. No numerical tensor witnesses rerun.

## 1. Actual split setting and theorem

Work over an algebraically closed field of characteristic zero, or the corresponding generic rank over an infinite field. Consider a true three-factor marked problem in dimensions (d+a_R,B,C), split the first vector factor as A_D⊕A_R of positive dimensions d≥2, a_R≥1, B,C≥2. Specialize each actual owner to one physical side of that split, except the split-axis A auxiliaries whose full A radial fibers already run across both. Every ordinary tangent owner's pure core p_i=y_i⊗z_i also supplies its full A radial fiber, crossing the split. Let S⊂W=Bspace⊗Cspace be the span of all genuine ordinary core points and all split-axis auxiliary pure core points, on BOTH sides plus the common A auxiliaries. Work on the generic open of constant dim S. Thus the fixed common part is A⊗S, and after quotient the remaining true owner subspaces are split-mark vector x_i times their actual reduced core tangent or core auxiliary subspaces. A non-split-axis auxiliary does NOT contribute an additional common radial mark to S.

Write donor marked profile (d,B,C; t,u,v,w) with t ordinary owners, u true local A-radial marks other than its own ordinary radials (global A auxiliaries and opposite ordinary labels), v B-axis auxiliaries, w C-axis auxiliaries. Let m=t+w be its row-owner count. Assume
    m > (d−1)B,
    t≥1,
    t−1 < (d−1)B.
All owners and core labels are true generic physical variables on their respective sides. Let j≥1 with
    s=min(d−1,(d−1)B−(t−1)),   j≤s.
Fix one donor ordinary label l. Let Q be the receiver's true cokernel (equivalently after quotient by A_R⊗S), at its generic actual local marked rank. Define the true rank of the receiving homologous fiber
    D_R=dim image(A_R⊗Bspace⊗z_l → Q)
using the actual core z_l of this SAME donor ordinary mark. Assume D_R≥j generically on the common physical tuple. One can verify this by the genuine rank increment test in §4, not by generic abstract block position.

Then actual physical donor-to-receiver C-auxiliary displacements give rank gain at least j above the sum of the two true local affine span ranks. No fictitious A radial data, no changing original owner counts, no assumption generic transfer matrices are arbitrary. In particular, when the mixed gap to the target expected parent rank is ≤j, with the genuine local ranks and all required raw count inequalities checked, this closes the desired rank for that node. The donor true full rank may be supplied by CP0886 but is not required merely for the stated gain relative to its actual local rank. Transpose B,C for the analogous B-auxiliary donor repair.

## 2. True projected row coefficient map of rank s

Fix the split vector x_l of the chosen donor ordinary. Put A'=A_D/<x_l>, dim d−1, and write ̅x_i for actual projections into this quotient. The other t−1 ordinary row products ̅x_i⊗y_i form a generic independent set in A'⊗B (because t−1<(d−1)B, and the quotient of each other independent split factor vector is freely variable). Let T be their span. For the fixed actual core y_l, projection further to A'⊗(B/<y_l>) sends these other t−1 true pure row products to freely variable pure products, so their generic projected rank is min(t−1,(d−1)(B−1)). Both product-span rank assertions admit pure coordinate basis witnesses conditioned on x_l,y_l, and their nonzero minors intersect on the same irreducible actual parameter space. Since the kernel of the second ambient projection is A'⊗y_l,
    dim(T∩(A'⊗y_l)) = max(0,t−1−(d−1)(B−1)).
Consequently the image of A'⊗y_l in (A'⊗B)/T has dimension exactly
    dim A'−max(0,t−1−(d−1)(B−1))
      = min(d−1,(d−1)B−(t−1))=s.

Set L=(d−1)B−(t−1)>0. There are at least L actual C-axis auxiliary row owners, since w=m−t≥(d−1)B+1−t=L. Choose a fixed subset I of L such labels. Generically their actual projected row products form a basis of (A'⊗B)/T, because each is an independent true product variable and such products span the ambient. This follows successively by avoiding any proper subspace for each new pure product; it is a nonempty rank-open condition, valid in joint actual data including the ordinary cores. We use only this subset, not arbitrary independent rows. In this basis the coefficient map of A'⊗y_l image is given by actual linear forms (λ_i)_{i∈I} on A', of combined rank s. Thus for every j≤s some j rows λ_i are independent at a witnessing actual tuple. By permutation symmetry among the selected L C-axis auxiliary labels, the same nonempty property holds for ANY fixed subset I0⊂I of size j: relabel that witnessing tuple inside the selected set. Their vanishing/nonvanishing determinant condition is rank-open on the common projected basis chart. The C-axis auxiliary labels do not enter S and are not present in the receiver's local geometry. This is the precise source rank assertion, not an assumption of independent abstract transfer coefficients.

## 3. True relation and physical transfer

For each alpha∈A', write its actual expansion in the full projected row basis,
    alpha⊗y_l =
      Σ_{ordinary i≠l} c_i(alpha) ̅x_i⊗y_i
      + Σ_{C-aux i∈I} λ_i(alpha) ̅x_i⊗y_i.
The coefficients are linear in alpha. Choose a linear lifting alpha↦a in A_D. Returning to full A_D⊗B, the exact difference has zero projection modulo x_l and hence equals x_l⊗β(alpha) for some actual linear β(alpha) in B. Tensor this exact identity with z_l:
    a⊗y_l⊗z_l =
      x_l⊗β(alpha)⊗z_l
      + Σ_{ordinary i≠l} c_i(alpha)x_i⊗y_i⊗z_l
      + Σ_{C-aux i∈I} λ_i(alpha)x_i⊗y_i⊗z_l.
All terms belong to actual raw donor columns: the left is the FULL genuine A radial of the chosen ordinary l; the first right term is its B-direction tangent arm; each other ordinary right term is its C-direction tangent arm (same owner x_i,y_i, variable z_l); every C-aux right term is its true whole C-fiber (same x_i,y_i, variable z_l). No radial is supplied for a non-A auxiliary. The left vanishes modulo the fixed common A_D⊗S because its actual p_l is in S. Hence the right side is an actual donor kernel relation in the quotient direct sum of reduced owner subspaces. In particular its C-aux component at each i∈I0 is λ_i(alpha)[y_i⊗z_l]. This argument works on the actual raw kernel even when a raw relation has redundant radial components; it never treats two independent freely chosen W labels as the same physical owner.

We next choose actual recipient displacement vectors a_i∈A_R for i∈I0. Condition on generic receiver geometry, including the fixed z_l and all shared S. The donor C-aux variables y_i are FREE with respect to this receiver, since those aux owners have no contribution to S or the receiver local owner list before motion. The decomposable products a_i⊗y_i⊗z_l span the full fiber A_R⊗B⊗z_l as a_i,y_i vary. If its actual image dimension D_R≥j, one can choose j such actual products whose images in Q are independent, simply because they span that image. This is a nonempty rank-open on the common joint parameter space of receiver and donor data plus displacements. It does NOT require S-independent ordinary pure labels. In particular receiver may genuinely depend on the chosen ordinary l's y_l,z_l; those are fixed during this probe choice. The generic D_R assertion and the coefficient-row rank-open above intersect, along with local rank charts, dim S, and any actual reduced rank requirements, on the SAME irreducible product of actual owner and displacement factor coordinates. All rank-open statements involving quotients are expressed as nonzero concatenated-span minors on the corresponding constant rank chart. Use one common tuple satisfying all conditions. At it the j chosen λ_i are independent and the j probes
    v_i=[a_i⊗y_i⊗z_l] in Q
are independent (therefore their C-aux reduced core components are nonzero).

Physically displace ONLY these j donor C-aux split vectors, x_i→x_i+ε a_i, and leave all other owner/core labels fixed. This does not change S or any actual ordinary radial, and for each moved owner its entire actual C-fiber changes linearly in ε. On the true donor relation indexed by alpha, the induced map to Q is exactly
    alpha ↦ Σ_{i∈I0} λ_i(alpha) v_i.
Since the λ_i independently span a j-dimensional coefficient quotient and the v_i independently span a j-dimensional receiving subspace, the map has rank j. It is the actual restricted donor kernel map, not a substitute independent-entry matrix. In particular the needed quotient source relations are genuinely independent modulo the kernel of this map, even if other unused raw relations exist.

For completeness, after quotient by fixed A⊗S, with actual reduced owner bases, the moving-column map has exact triangular form
    [ J_D       0 ]
    [ ε B_move  J_R ],
where all receiver owner columns remain unchanged (no spill back). For ε≠0 its rank is rank J_D+rank J_R+rank(π_Q B_move|ker J_D): eliminate the image of J_D in the first component; on combinations with zero first component the remaining map modulo im J_R is precisely this restriction. Applying the displayed rank j establishes the claimed physical gain. The actual coordinate specialization lies in the unrestricted parent physical parameter space. Nonzero physical minor proves the generic lower bound. If a genuine expected ambient/raw upper bound meets it, this yields exact rank. No additional higher-order or bidirectional assumption needed.

## 4. Actual receiving-fiber rank test, including CP0886 and width one

The chosen donor ordinary l contributes one genuine shared A radial in the receiver local profile, regarded there as an A_R-aux mark rather than a receiving ordinary. Thus receiver u_R≥1 and one of these true radials is exactly A_R⊗y_l⊗z_l. Define the augmented rank test by retaining all other receiver owners and replacing just this one mark by a B-axis auxiliary at a freely chosen true receiver split vector a_0 and the SAME z_l, with actual fiber a_0⊗B⊗z_l. Compare original true receiver rank to true rank of that replacement profile
    (t_R,u_R,v_R,w_R) → (t_R,u_R−1,v_R+1,w_R).
In width one, this replacement's B fiber is exactly A_R⊗B⊗z_l since a_0 nonzero and dim A_R=1; it physically contains the removed radial. Thus on a joint generic rank chart the rank difference equals D_R, including all remaining S constraints. All new receiver data are independently variable within their local profile; the removed y_l now unused there can retain its original independent variable for original comparison. For generic original and generic replacement ranks, the two nonempty opens intersect on the same enlarged actual parameter product.

For arbitrary receiver width a_R, the same comparison is EXACT whenever its row-owner count m_R=t_R+w_R≥(a_R−1)B. Indeed CP0886 §2 proves generic actual contraction injective for the new NONORDINARY column owner (its split vector a_0 independent of the unchanged row owners). Hence its true B fiber constraint in the conormal forces H(−,z_l)=0, i.e. the new receiver span contains the WHOLE A_R⊗B⊗z_l, even in equality row gate. Equivalently if row rank is already ambient, that containment is immediate. In particular it contains the old removed radial. The new receiver span is exactly the old receiver span plus this whole fiber: one inclusion just proved, the other from all unchanged columns plus the new small B fiber lying in the old span plus whole fiber. Both profiles have unchanged row count high gate, so CP0886 formula gives their exact generic ranks. Their difference is D_R on the common generic tuple. No rank count from one independently changed core is imported; z_l is physically the same marked ordinary core in both receiver-side problems. For other receiver profiles one may use a separately proved true augmented-fiber rank or directly prove D_R; no universal replacement equality without the containment just established.

## 5. Explicit arbitrary-width marked family, including tight perfect loss1

Let d≥2, B≥d+1, C≥2 and d divide (B−1)(C−1). Define
    u=(B−1)(C−1)/d,   w=(d−1)B,
and take arbitrary integer v≥0. On parent vector dimensions (d+1,B,C), marked profile t=1 ordinary, u A-aux, v B-aux, w C-aux, exact generic affine rank is
    min((d+1)BC, d+B+C−1+(d+1)u+Bv+Cw).
This is a family of arbitrary marked counts v at fixed prescribed such dimensions. It is NOT all ordinary ranks in those formats.

Proof: split first axis d+1 into donor width d and receiver width1. Put the one ordinary and all w genuine C-aux owners in donor, all v genuine B-aux owners in receiver, and allow u global A auxiliaries across both. Thus local donor profile (t=1,u,v_D=0,w), local receiver (t_R=0,u_R=u+1,v,w_R=0), common q=u+1. The actual generic common S has dimension u+1. For any need to use nominal raw reduced U dimensions, H=BC−u−1≥(BC+B+C−3)/2≥B+C−2≥max(B,C), by d≥2. The generic true row fiber and core reduced-rank assertions follow by independent pure marks avoiding the fixed tangent/fiber up to quotient dimension as usual.

Donor CP0886 has m=(d−1)B+1, n=1, residual r=B−1≥d, cell q'=C−1, min(d,r)u=(B−1)(C−1)=rq'. Hence true donor full rank dBC. Its nominal raw excess is exactly
    κ=(d+B+C−2)+du+Cw − dBC=d−1.
For receiver width1 with only v B-axis auxiliary fibers and u+1 pure A-radial points, exact rank by ordinary matrix row/column formula (or CP0886 d=1) is
    rank_R=B min(v,C)+min(u+1,B(C−v)_+).
Write Q=max(0,B(C−v)−u−1). If Q=0 receiver already full, no transfer needed. If Q>0 then v<C and receiver true rank equals its raw count u+1+Bv=BC−Q and it is injective in the raw reduced domain. Replacing the chosen ordinary's receiver radial by a B auxiliary gives new rank
    B min(v+1,C)+min(u,B(C−v−1)_+).
The common true promotion rank gain is exactly D_R=min(B−1,Q) (§4). The theorem source parameter s=d−1 since t=1. Choose j=min(d−1,Q)≤D_R (B≥d+1), j≤s. The actual mixed gain by §3 is j. Parent nominal raw count M_raw equals sum of both child nominal raw counts:
    M_raw=d+B+C−1+(d+1)u+Bv+Cw
         = ((d+B+C−2)+du+Cw)+(u+1+Bv).
If Q>0, M_raw−ambient=κ−Q; combined actual rank after transfer is ambient−Q+min(κ,Q)=min(ambient,M_raw). If Q=0 both local spans full, and parent raw≥ambient. This proves exact formula at every listed v, including lower/perfect/upper marked profiles. Strict high donor conditions checked physically; no pair identification or duplicated core used. 

An explicit perfect subfamily for EVERY d≥2 is obtained by choosing B≥d+1 and k≥0 with d dividing (B−1)k, and setting
    C=B k+d²+1,
    u=(B−1)(C−1)/d,
    v=C−((B−1)k/d+d),    w=(d−1)B.
C≥d²+1 and v is an integer with 0≤v<C since C−v≥d and v=(Bk−(B−1)k/d)+d²+1−d≥0. Then B(C−v)=u+d, so Q=d−1=κ, perfect raw=ambient. The physical transfer gains all d−1. The smallest d=2,B=3,k=0 gives dimensions (3,3,5), t=1, aux(A,B,C)=(4,3,3), actual donor width2 rank30 with one excess, receiver width1 rank14 with gap1; the physical one-way actual rank1 gives perfect45. The original strict or nonstrict CP0886 high-count gate fails on EACH of the three distinguished axes in this perfect family: 
- A=d+1: row count 1+w=(d−1)B+1<dB; column count 1+v≤C<dC.
- B: other factors A,C, row count 1+w<(B−1)(d+1) since difference 2B−d−2>0; column count 1+u<(B−1)C since d≥2, B≥3, C≥5.
- C: other factors A,B, row count 1+v≤C<(C−1)(d+1); column count 1+u<(C−1)B by d≥2, B≥3, C≥5.
No binary factor is present in parent. It is not claimed other independent previously proved gates cannot cover some of these profiles; this shows the new actual relation mechanism reaches genuinely tight (κ=Q=1) and arbitrary larger perfect mixed rooms with failure of direct high-count terminal evaluator in the parent.

## 6. Arithmetic-only reproduction

The exact proof is symbolic geometry and CP0886, no external raw matrix assumed generic. Arithmetic replay below checks the donor/receiver raw gap identities, gain threshold, marked expected rank min, explicit perfect formula and direct high gate failure for selected integer instances. No old tensor rank witness reexecuted. The replay supports, but does not replace, the proof.
```python
#!/usr/bin/env python3
# Exact arithmetic for strict-high-owner radial relation family; not a rank evaluator.
samples=0; perfect=0; below=0; above=0
for d in range(2,9):
 for B in range(d+1,23):
  for C in range(2,31):
   if (B-1)*(C-1)%d: continue
   u=(B-1)*(C-1)//d
   w=(d-1)*B
   assert B*C-u-1>=max(B,C,B+C-2)
   m=w+1;n=1;r=d*B-m;q=C-1
   assert r>=d and d*u==r*q
   rawD=d+B+C-2+d*u+w*C
   assert rawD-d*B*C==d-1
   for v in range(C+3):
    rawP=d+B+C-1+(d+1)*u+B*v+C*w
    rawR=u+1+B*v
    assert rawP==rawD+rawR
    Q=max(0,B*C-rawR)
    rankR=B*min(v,C)+min(u+1,B*max(C-v,0))
    assert rankR==B*C-Q
    rankNew=B*min(v+1,C)+min(u,B*max(C-v-1,0))
    if Q>0:
     assert rankNew-rankR==min(B-1,Q)
     j=min(d-1,Q)
     assert j<=rankNew-rankR and j<=d-1
    else: j=0
    assert d*B*C+rankR+j==min(rawP,(d+1)*B*C)
    samples+=1
    perfect+=rawP==(d+1)*B*C
    below+=rawP<(d+1)*B*C
    above+=rawP>(d+1)*B*C
explicit=0
for d in range(2,10):
 for B in range(d+1,30):
  for k in range(0,12):
   if (B-1)*k%d:continue
   C=B*k+d*d+1
   u=(B-1)*(C-1)//d
   v=C-((B-1)*k//d+d)
   w=(d-1)*B
   assert 0<=v<C and B*(C-v)-u-1==d-1
   assert d+B+C-1+(d+1)*u+B*v+C*w==(d+1)*B*C
   fmt=(d+1,B,C);aux=(u,v,w)
   for i in range(3):
    j,k0=[x for x in range(3) if x!=i]
    assert 1+aux[k0]<(fmt[i]-1)*fmt[j]
    assert 1+aux[j]<(fmt[i]-1)*fmt[k0]
   explicit+=1
print("family arithmetic cases",samples,"lower",below,"perfect",perfect,"upper",above)
print("perfect family cases outside direct high-count gates",explicit)
print("PASS")
```

Actual Python 3 stdin execution rc=0:
```text
family arithmetic cases 31442 lower 20000 perfect 172 upper 11270
perfect family cases outside direct high-count gates 1064
PASS
```
