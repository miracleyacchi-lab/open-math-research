import Eight721
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxRecDepth 34000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (RectangularH3.PaperPencil.HighOff2227 K) := by
  unfold RectangularH3.PaperPencil.HighOff2227
  infer_instance
local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance
local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance

-- Guard692
theorem budget692_both {a b c : ℕ} (ha:7≤a) (hb:7≤b) (hc:a+b-2+5≤c) :
    2*(a+b)<expected a b c := by
  have hb7 : 7≤b := by omega
  have lower : 7*(a+b)≤a*b+49 := by
    zify at ha hb7 ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb7)]
  have strict : 2*(a+b)*(a+b+c-2)<a*b*c := by
    have d : a+b+c-2+2=a+b+c := by omega
    by_cases big : 17≤a+b
    · have paid : 4*(a+b)≤a*b := by omega
      exact lt_of_lt_of_le (by nlinarith only [Nat.mul_lt_mul_of_pos_left (by omega : a+b+c-2<2*c) (by omega : 0<a+b)]) (Nat.mul_le_mul_right c paid)
    have dbl : 7*(a+b)≤2*(a*b) := by omega
    nlinarith only [Nat.mul_le_mul_right c dbl,Nat.mul_lt_mul_of_pos_left (by omega : 4*(a+b+c-2)<7*c) (by omega : 0<a+b)]
  rw [expected,Nat.ceilDiv_eq_add_pred_div,Nat.lt_div_iff_mul_lt (by omega)]
  omega


-- Guard692
theorem twoDirections692_both {a b c : ℕ} (ha:7≤a)(hb:7≤b)(hc:a+b-2+5≤c) :
    let r:=expected a b c
    Contact.Generic (fun z : PaperPairOnly2135 a b r→ℂ => ∀ (n:ℕ)
      (A:Fin n→Fin a→ℂ) (C:Fin n→Fin b→ℂ),
      (∀ (k:Fin r) (i j:Fin n),
        (∑x,A i x*z (.inl (k,x)))*(∑y,C j y*z (.inr (k,y)))=
        (∑x,A j x*z (.inl (k,x)))*(∑y,C i y*z (.inr (k,y)))) →
      A=0 ∨ C=0 ∨ ∃ v : Fin n→ℂ, v≠0 ∧ (∀ x,∃ d:ℂ,∀ i,A i x=d*v i) ∧
        (∀ y,∃ d:ℂ,∀ i,C i y=d*v i)) := by
  classical
  obtain ⟨q,nq,ok⟩:=Pair724.avoid (budget692_both ha hb hc)
  refine ⟨q,nq,?_⟩
  intro z nz n A C minors
  have det(i j:Fin n)(x:Fin a)(y:Fin b) : A i x*C j y=A j x*C i y := by
    apply ok z nz (A i) (A j) (C j) (C i) _ x y
    intro k
    have e:=sub_eq_zero.mpr (minors k i j)
    simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib] at e
    convert e using 1
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  by_cases aa : A=0
  · exact .inl aa
  by_cases cc : C=0
  · exact .inr (.inl cc)
  obtain ⟨i,x,hx⟩ : ∃ i x,A i x≠0 := by by_contra! bad;exact aa (funext fun i=>funext (bad i))
  obtain ⟨j,y,hy⟩ : ∃ j y,C j y≠0 := by by_contra! bad;exact cc (funext fun i=>funext (bad i))
  have hi : C i y≠0 := by
    intro zero
    have h:=det i j x y
    rw [zero,mul_zero] at h
    exact mul_ne_zero hx hy h
  refine .inr (.inr ⟨fun t=>A t x,fun h=>hx (congrFun h i),?_,?_⟩)
  · intro l
    refine ⟨A i l/A i x,fun t=>?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hx]
    apply mul_right_cancel₀ hi
    calc
      _=A i x*(A t l*C i y) := by ring
      _=A i l*(A t x*C i y) := by rw [det t i l y,det t i x y];ring
      _=_ := by ring
  · intro l
    refine ⟨C i l/A i x,fun t=>?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hx,mul_comm,mul_comm (C i l)]
    exact det i t x l

-- Next693
theorem paper724_one_more_genuine_joint_pair_in_any_surviving_quotient1620_both {a b c:ℕ}
    (ha:7≤a)(hb:7≤b)(hc:a+b-2+5≤c):
    let r:=expected a b c
    Contact.Generic (fun z:PaperPairOnly2135 a b r→ℂ=>∀(n:ℕ)
      (A:Fin n→Fin a→ℂ)(C:Fin n→Fin b→ℂ),A≠0→C≠0→
      1<finrank ℂ (span ℂ (Set.range (fun x:Fin a=>fun i:Fin n=>A i x))⊔
        span ℂ (Set.range (fun y:Fin b=>fun i:Fin n=>C i y)) :Submodule ℂ (Fin n→ℂ))→
      ∃k:Fin r,LinearIndependent ℂ (![fun i=>∑x,A i x*z (.inl (k,x)),
                                         fun i=>∑y,C i y*z (.inr (k,y))]:Fin 2→Fin n→ℂ)):=by
  classical
  dsimp only
  obtain ⟨g,hg,guard⟩:=twoDirections692_both ha hb hc
  refine ⟨g,hg,?_⟩;intro z hz n A C ha0 hc0 dim
  by_contra! no
  have minors(k:Fin (expected a b c))(i j:Fin n):
      (∑x,A i x*z (.inl (k,x)))*(∑y,C j y*z (.inr (k,y)))=
      (∑x,A j x*z (.inl (k,x)))*(∑y,C i y*z (.inr (k,y))):=by
    by_contra neq
    exact no k (paper724_two_vectors_independent_of_a_coordinate_minor1620
      (fun i=>∑x,A i x*z (.inl (k,x))) (fun i=>∑y,C i y*z (.inr (k,y))) i j neq)
  rcases guard z hz n A C minors with a0|c0|⟨v,hv,alongA,alongC⟩
  · exact ha0 a0
  · exact hc0 c0
  · let line:=span ℂ ({v}:Set (Fin n→ℂ))
    have arm {I:Type}(s:I→Fin n→ℂ)(along:∀x,∃d:ℂ,∀i,s x i=d*v i):
        span ℂ (Set.range s)≤line:=by
      apply span_le.mpr
      rintro _ ⟨x,rfl⟩
      obtain ⟨d,eq⟩:=along x
      have e:s x=d • v:=funext eq
      rw [e]
      exact line.smul_mem d (subset_span (Set.mem_singleton _))
    have le:=Submodule.finrank_mono (sup_le
      (arm (fun x i=>A i x) alongA) (arm (fun y i=>C i y) alongC))
    have one:finrank ℂ line=1:=finrank_span_singleton hv
    omega

-- Next693
theorem paper724_one_mark_guard_precedes_every_raw_dependent_ambient_and_prefix1645_both
    {a b c:ℕ}
    (ha:7≤a)(hb:7≤b)(hc:a+b-2+5≤c):
    let r:=expected a b c
    Contact.Generic (fun z:PaperPairOnly2135 a b r→ℂ=>∀(V:Type)[AddCommGroup V][Module ℂ V][Module.Finite ℂ V](A:Fin a→V)(C:Fin b→V)
      (N:Submodule ℂ V), span ℂ (Set.range A)⊔span ℂ (Set.range C)=⊤→
      (¬span ℂ (Set.range A)≤N)→(¬span ℂ (Set.range C)≤N)→1<finrank ℂ (V⧸N)→
      ∃k:Fin r,LinearIndependent ℂ
        (N.mkQ ∘ (![∑x,z (.inl (k,x)) • A x,∑y,z (.inr (k,y)) • C y]:Fin 2→V))):=by
  classical
  dsimp only
  obtain ⟨q,hq,hit⟩:=paper724_one_more_genuine_joint_pair_in_any_surviving_quotient1620_both ha hb hc
  refine ⟨q,hq,?_⟩;intro z hz V vadd vmod vfin A C N total aliveA aliveC room
  let n:=finrank ℂ (V⧸N)
  let e:(V⧸N)≃ₗ[ℂ](Fin n→ℂ):=(Module.finBasis ℂ (V⧸N)).equivFun
  let t:=e.toLinearMap.comp N.mkQ
  have onto:Function.Surjective t:=e.surjective.comp N.mkQ_surjective
  have surviving {I:Type}(u:I→V)(notIn:¬span ℂ (Set.range u)≤N):
      (fun i j=>(t (u j)) i)≠0:=by
    intro eq;apply notIn;apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero N).mp
    apply e.injective
    rw [map_zero]
    funext i
    exact congrFun (congrFun eq i) j
  have whole:span ℂ (Set.range (t ∘ A))⊔span ℂ (Set.range (t ∘ C))=⊤:=by
    have hh:=congrArg (Submodule.map t) total
    simpa only [Submodule.map_sup,Submodule.map_span,←Set.range_comp,Submodule.map_top,
      range_eq_top.mpr onto] using hh
  have cd:1<finrank ℂ (span ℂ (Set.range (t ∘ A))⊔span ℂ (Set.range (t ∘ C)):Submodule ℂ (Fin n→ℂ)):=by
    rw [whole,finrank_top];simpa [n] using room
  obtain ⟨k,ind⟩:=hit z hz n (fun i x=>(t (A x)) i) (fun i y=>(t (C y)) i)
    (surviving A aliveA) (surviving C aliveC) cd
  refine ⟨k,LinearIndependent.of_comp e.toLinearMap ?_⟩
  convert ind using 1
  funext j i
  have cases2 : j=0 ∨ j=1 := (by decide : ∀ j:Fin 2, j=0 ∨ j=1) j
  rcases cases2 with rfl|rfl <;>
    simp only [Function.comp_apply,Matrix.cons_val_one,Matrix.cons_val_zero,
      LinearMap.coe_comp,LinearEquiv.coe_coe,map_sum,map_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,t,LinearMap.comp_apply,mul_comm]

-- Pick695
theorem paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651_both
    {a b c:ℕ}(ha:7≤a)(hb:7≤b)(hc:a+b-2+5≤c)(br:b≤expected a b c):
    let r:=expected a b c
    Contact.Generic (fun z:PaperPairOnly2135 a b r→ℂ=>
      let x:=fun (k:Fin r)(i:Fin a)=>z (.inl (k,i))
      let y:=fun (k:Fin r)(i:Fin b)=>z (.inr (k,i))
      span ℂ (Set.range x)=⊤ ∧ span ℂ (Set.range y)=⊤ ∧
      ∀(V:Type)[AddCommGroup V][Module ℂ V][Module.Finite ℂ V]
        (A:(Fin a→ℂ)→ₗ[ℂ]V)(C:(Fin b→ℂ)→ₗ[ℂ]V)(o:Fin r),
        A (x o)=0→C (y o)=0→ range A⊔range C=⊤→
        ∀N:Submodule ℂ V,(¬range A≤N)→(¬range C≤N)→1<finrank ℂ (V⧸N)→
        ∃k:{k:Fin r//k≠o},LinearIndependent ℂ
           (N.mkQ ∘ (![A (x k.val),C (y k.val)]:Fin 2→V))):=by
  classical
  let r:=expected a b c
  obtain ⟨q,hq,test⟩:=paper724_one_mark_guard_precedes_every_raw_dependent_ambient_and_prefix1645_both ha hb hc
  let px:Fin r×Fin a↪PaperPairOnly2135 a b r:=Function.Embedding.inl
  let py:Fin r×Fin b↪PaperPairOnly2135 a b r:=Function.Embedding.inr
  obtain ⟨qx,hx,tx⟩:=high_original_mark_axis_open2227 px (Fin.castLEEmb (show a≤expected a b c by have :=budget692_both ha hb hc;omega)) ⟨0,by omega⟩
  obtain ⟨qy,hy,ty⟩:=high_original_mark_axis_open2227 py (Fin.castLEEmb br) ⟨0,by omega⟩
  refine ⟨q*(qx*qy),mul_ne_zero hq (mul_ne_zero hx hy),?_⟩
  intro z nz
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at nz
  let x:=fun (k:Fin r)(i:Fin a)=>z (.inl (k,i))
  let y:=fun (k:Fin r)(i:Fin b)=>z (.inr (k,i))
  have x0:span ℂ (Set.range x)=⊤:=(tx z nz.2.1).1
  have y0:span ℂ (Set.range y)=⊤:=(ty z nz.2.2).1
  refine ⟨x0,y0,?_⟩
  intro V vadd vmod vfin A C o za zc top N na nc room
  let ax:=fun i:Fin a=>A (Pi.single i 1)
  let cy:=fun j:Fin b=>C (Pi.single j 1)
  have ra:span ℂ (Set.range ax)=range A:=(paper724_basis_and_off_owner_marks_span_the_true_unchanged_arm1649 A x o za x0).2
  have rc:span ℂ (Set.range cy)=range C:=(paper724_basis_and_off_owner_marks_span_the_true_unchanged_arm1649 C y o zc y0).2
  obtain ⟨k,ind⟩:=test z nz.1 V ax cy N (by rwa [ra,rc])
    (by rwa [ra]) (by rwa [rc]) room
  have la:(∑i,z (.inl (k,i)) • ax i)=A (x k):=
    paper724_the_original_contraction_is_the_true_mark_combination1649 A (x k)
  have lc:(∑i,z (.inr (k,i)) • cy i)=C (y k):=
    paper724_the_original_contraction_is_the_true_mark_combination1649 C (y k)
  rw [la,lc] at ind
  have other:k≠o:=by
    intro eq;subst k
    apply ind.ne_zero 0
    change N.mkQ (A (x o))=0
    change A (x o)=0 at za
    rw [za,map_zero]
  exact ⟨⟨k,other⟩,ind⟩

-- Source696
theorem paper724_true_original_kernel_and_genuine_high_arm_ranks_supply_mixed_rank1656_both
    {a b c h:ℕ}{O:Type}[Fintype O](ha:7≤a)(hab:7≤b)(hc:a+b-2+5≤c)(br:b≤expected a b c):
    let r:=expected a b c
    ∃q:MvPolynomial (PaperPairOnly2135 a b r) ℂ,q≠0 ∧
      ∀(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)(o:Fin r),
        eval (u ∘ Sum.inl) q≠0→((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0→
        2*h≤paperRawOwnerRank1716 u F o→
        (∀flip:Bool,h≤finrank ℂ (span ℂ (Set.range (fun j=>paper724WholeSourceArm1635 flip o j u F))))→
        (∀(j:Fin (h+1))(flip:Bool)(s t:Fin j.val↪Fin r),(∀i,s i≠o)→(∀i,t i≠o)→
          ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o s)).map (eval (Sum.elim u F))).rank=
          ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o t)).map (eval (Sum.elim u F))).rank)→
        ∃e:Fin h↪Fin r,(∀k,e k≠o) ∧
          ((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(e j,o)) (fun j:Fin h=>(o,e j)))).map
            (eval (Sum.elim u F))).rank=2*h:=by
  classical
  dsimp only
  obtain ⟨q,nq,guard⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651_both ha hab hc br
  refine ⟨q,nq,?_⟩
  intro u F o pass Fker room high sym
  obtain ⟨tx,ty,wedge⟩:=guard (u ∘ Sum.inl) pass
  obtain ⟨X,Y,readX,readY,killX,killY,dim⟩:=high_origin_owner_span2227 u F Fker o
  let r:=expected a b c
  let T:Submodule ℂ (Fin r→ℂ):=range X⊔range Y
  have lx:range X≤T:=le_sup_left
  have ly:range Y≤T:=le_sup_right
  let A:=X.codRestrict T (fun v=>lx (LinearMap.mem_range_self X v))
  let C:=Y.codRestrict T (fun v=>ly (LinearMap.mem_range_self Y v))
  have ra:range A=(range X).submoduleOf T:=LinearMap.range_codRestrict _ _ _
  have rc:range C=(range Y).submoduleOf T:=LinearMap.range_codRestrict _ _ _
  have full:range A⊔range C=⊤:=by
    rw [ra,rc,←Submodule.submoduleOf_sup_of_le lx ly];exact Submodule.submoduleOf_self T
  have la:∀j:Fin r,X (paperRawX1716 u j)=paper724WholeSourceArm1635 false o j u F:=
    fun j=>funext (readX (paperRawX1716 u j))
  have lcy:∀j:Fin r,Y (paperRawY1716 u j)=paper724WholeSourceArm1635 true o j u F:=
    fun j=>funext (readY (paperRawY1716 u j))
  have rX:span ℂ (Set.range (fun j=>paper724WholeSourceArm1635 false o j u F))=range X:=by
    have eq:(X ∘ paperRawX1716 u)=(fun j=>paper724WholeSourceArm1635 false o j u F):=funext la
    erw [←eq,Set.range_comp,←Submodule.map_span,tx,Submodule.map_top]
  have rY:span ℂ (Set.range (fun j=>paper724WholeSourceArm1635 true o j u F))=range Y:=by
    have eq:(Y ∘ paperRawY1716 u)=(fun j=>paper724WholeSourceArm1635 true o j u F):=funext lcy
    erw [←eq,Set.range_comp,←Submodule.map_span,ty,Submodule.map_top]
  have highX:=high false
  have highY:=high true
  rw [rX] at highX;rw [rY] at highY
  have za:A (paperRawX1716 u o)=0:=Subtype.ext killX
  have zc:C (paperRawY1716 u o)=0:=Subtype.ext killY
  apply paper724_both_high_original_arms_at_one_raw_record_give_true_mixed_rank1654 u F o T A C la lcy za zc full
  · rw [ra,(Submodule.submoduleOfEquivOfLe lx).finrank_eq];exact highX
  · rw [rc,(Submodule.submoduleOfEquivOfLe ly).finrank_eq];exact highY
  · exact dim ▸ room
  · exact tx
  · exact ty
  · exact wedge T A C o za zc full
  · exact sym

-- Image697
theorem paper724_original_low_arms_all_gain_or_each_has_a_real_two_h_mixed_source1719_both
    {a b c h mu p w:ℕ}{O:Type}[Fintype O]
    (ha:7≤a)(hab:7≤b)(hc:a+b-2+5≤c)(br:b≤expected a b c)(large:2*h≤w)
    (cap:∀u:PaperRawPairVars1716 a b (expected a b c) O→ℂ,
      ((paperRawKernelPoly1716 a b (expected a b c) O).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=expected a b c) O mu p w)
    (q:MvPolynomial (PaperRawPairVars1716 a b (expected a b c) O⊕PaperRawFVars1716 a b (expected a b c)) ℂ)
    (hit:paperKernelHit1550 (paperRawKernelPoly1716 a b (expected a b c) O) mu q):
    let r:=expected a b c
    ∃(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ),
      paperRawPairLayer1716 mu u F ∧ eval (Sum.elim u F) q≠0 ∧
      paperRawSupportRank1716 u F=p ∧ (∀i,paperRawOwnerRank1716 u F i=w) ∧
      ((∃flip:Bool,∀o:Fin r,paper724WholeRank1657 u F o flip<h ∧
        ∀(j:ℕ),j≤h→∀(s:Fin j↪Fin r),(∀t,s t≠o)→
          let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip o t u F))
          let next:=fun l=>paper724WholeSourceArm1635 (!flip) o (s l) u F
          LinearIndependent ℂ (W.mkQ ∘ next) ∧
            ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o s)).map (eval (Sum.elim u F))).rank=
              paper724WholeRank1657 u F o flip+j) ∨
       (∀o:Fin r,∃e:Fin h↪Fin r,(∀j,e j≠o) ∧
        ((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(e j,o)) (fun j:Fin h=>(o,e j)))).map
           (eval (Sum.elim u F))).rank=2*h)):=by
  classical
  dsimp only
  obtain ⟨q1,n1,arms⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651_both ha hab hc br
  obtain ⟨q2,n2,bothHigh⟩:=paper724_true_original_kernel_and_genuine_high_arm_ranks_supply_mixed_rank1656_both
    (h:=h) (O:=O) ha hab hc br
  obtain ⟨u,F,layer,pass,test,rP,rW,unif⟩:=paper724_true_bidirectional_prefix_uniformity_and_marks_on_the_same_pw_peak1638
    (h:=h) peak cap (q1*q2) (mul_ne_zero n1 n2) q hit
  erw [map_mul,mul_ne_zero_iff] at test
  obtain ⟨x,y,_⟩:=arms (u ∘ Sum.inl) test.1
  refine ⟨u,F,layer,pass,rP,rW,?_⟩
  let anchor:Fin (expected a b c):=⟨0,by omega⟩
  have run(flip:Bool)(low:∀o,paper724WholeRank1657 u F o flip<h):
      ∀o,paper724WholeRank1657 u F o flip<h ∧
        ∀(j:ℕ),j≤h→∀(s:Fin j↪Fin (expected a b c)),(∀t,s t≠o)→
          let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip o t u F))
          let next:=fun l=>paper724WholeSourceArm1635 (!flip) o (s l) u F
          LinearIndependent ℂ (W.mkQ ∘ next) ∧
            ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o s)).map (eval (Sum.elim u F))).rank=
              paper724WholeRank1657 u F o flip+j:=by
    intro o
    refine ⟨low o,paper724_one_original_low_owner_all_prefixes_really_gain_in_its_native_matrix1714
      u F o layer.2 x y flip ?_ (fun j=>unif j flip o o)⟩
    rw [rW o];have sl:=low o;omega
  rcases paper724_one_and_the_same_low_orientation_or_all_owners_genuinely_high1657 u F anchor unif with low|low|largeBoth
  · exact Or.inl ⟨false,run false low⟩
  · exact Or.inl ⟨true,run true low⟩
  · right;intro o
    exact bothHigh u F o test.2 layer.2 (by rw [rW o];exact large) (largeBoth o) (fun j flip=>unif j flip o o)

-- Live698
theorem paper724_all_original_live_Hj_at_every_record_on_the_genuine_two_h_peak1728_both
    {a b c r h mu w:ℕ}{O:Type}[Fintype O](top:r=expected a b c)
    (ha:7≤a)(ab:7≤b)(hc:a+b-2+5≤c)(br:b≤r)(hR:h+1≤r)
    (area:r≤a*b)(edge:a+b-2≤a*b-r)(big:2*h≤w)
    (cap:∀u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (seed:∃u:PaperRawPairVars1716 a b r O→ℂ,((paperRawKernelPoly1716 a b r O).map (eval u)).rank=mu):
    ∃q:MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q ∧
      ∀(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ),
        eval (Sum.elim u F) q≠0→paperRawPairLayer1716 mu u F→(∀i,paperRawOwnerRank1716 u F i=w)→
        ∀(N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)(M:Matrix (Fin (a*b-r)) (Fin r) ℂ),
        Function.Injective N.mulVec→ range N.mulVecLin=ker (highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin→
        N*M=paperLiteralSupport1550 F→
        let T(i:Fin r):=Nᵀ*paperRawArms2135 u i
        let S:=paperPhysicalS2135 T M
        (∀i,(Mᵀ*T i).rank=w)→
        ∀j:Fin (min a (min b r)),let n:=j.val+1
          n≤h+1→∀s:Fin n↪Fin r,∀Z:Submodule ℂ (Fin (a*b-r)→ℂ),
          0<finrank ℂ (Z⊓⨅i,ker (T (s i))ᵀ.mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ))→
          n*(a+b-2-w)≤finrank ℂ (⨆i,S⊓range (T (s i)).mulVecLin :Submodule ℂ (Fin (a*b-r)→ℂ)):=by
  classical
  subst r
  let r:=expected a b c
  have a0:0<a:=by omega
  have b0:0<b:=by omega
  have ar:a≤r:=by dsimp only [r]; have :=budget692_both ha ab hc;omega
  obtain ⟨qg,hitg,orbit⟩:=paper724_every_flag_point_on_one_mutual_guard_preserves_all_the_original_arm_orbits1727 (h:=h) cap seed
  obtain ⟨q1,n1,axes⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651_both ha ab hc br
  obtain ⟨q2,n2,toPair⟩:=paper724_true_original_kernel_and_genuine_high_arm_ranks_supply_mixed_rank1656_both
    (h:=h) (O:=O) ha ab hc br
  obtain ⟨q3,n3,marks⟩:=paper_same_marked_open_for_all_early_arms a0 b0 ar area edge
  obtain ⟨q4,n4,paired⟩:=paper724_actual_nondying_Hj_for_every_prefix_from_joint_pair_rank1632 a0 b0 ar hR area edge
  let A:=paperRawKernelPoly1716 a b r O
  let qm:=q1*q2*(q3*q4)
  let qr:=rename (Sum.inl:PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r O) qm
  have qr0:qr≠0:=fun z=>(mul_ne_zero (mul_ne_zero n1 n2) (mul_ne_zero n3 n4))
      ((rename_eq_zero_iff_of_injective qm Sum.inl_injective).mp z)
  obtain ⟨v,rv⟩:=id seed
  obtain ⟨d,pd,lower⟩:=high_rank_guard_at_seed2135 A v
  have hitM:paperKernelHit1550 A mu (rename Sum.inl qr):=
    high_raw_test_hit2135 A mu d (fun z=>pd (z ▸ map_zero _)) (fun u nz=>le_antisymm (cap u) (rv ▸ lower u nz)) qr qr0
  refine ⟨qg*(rename Sum.inl qr : MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ),paper_actual_kernel_test_product1550 A mu cap _ _ hitg hitM,?_⟩
  intro u F pass layer ow N M inj rad supp T S rw0
  erw [map_mul,mul_ne_zero_iff] at pass
  obtain ⟨pre,pair⟩:=orbit u F layer pass.1
  have qs:(eval (u ∘ Sum.inl) q1≠0 ∧ eval (u ∘ Sum.inl) q2≠0) ∧
      (eval (u ∘ Sum.inl) q3≠0 ∧ eval (u ∘ Sum.inl) q4≠0):=by
    have passM:=pass.2
    erw [eval_rename] at passM
    change eval u (rename Sum.inl qm)≠0 at passM
    erw [eval_rename] at passM
    unfold qm at passM
    erw [map_mul,map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at passM
    exact passM
  obtain ⟨tx,ty,_⟩:=axes (u ∘ Sum.inl) qs.1.1
  obtain ⟨_,each,guard⟩:=marks O u N qs.2.1 inj M w rw0
  let anchor:Fin r:=⟨0,by dsimp only [r];omega⟩
  have whenLow(flip:Bool)(small:∀o:Fin r,paper724WholeRank1657 u F o flip<h):
      ∀j:Fin (min a (min b r)),let n:=j.val+1
        n≤h+1→∀s:Fin n↪Fin r,∀Z:Submodule ℂ (Fin (a*b-r)→ℂ),
        0<finrank ℂ (Z⊓⨅i,ker (T (s i))ᵀ.mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ))→
        n*(a+b-2-w)≤finrank ℂ (⨆i,S⊓range (T (s i)).mulVecLin :Submodule ℂ (Fin (a*b-r)→ℂ)):=by
    intro j n bound s Z pos
    obtain ⟨⟨phi,px⟩,⟨psi,py⟩,outside⟩:=guard j s Z pos
    have ind (i:Fin n):
        let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip (s i) t u F))
        LinearIndependent ℂ (W.mkQ ∘ (fun l:{j:Fin n//j≠i}=>paper724WholeSourceArm1635 (!flip) (s i) (s l.val) u F)):=by
      intro W
      let J:={j:Fin n//j≠i}
      let m:=Fintype.card J
      have mb:m≤h:=by
        dsimp only [m,J]
        rw [Fintype.card_subtype_compl (fun j:Fin n=>j=i),Fintype.card_subtype_eq,Fintype.card_fin];omega
      let e:=Fintype.equivFin J
      let sub:J↪Fin r:=(Function.Embedding.subtype (fun j:Fin n=>j≠i)).trans s
      let p:Fin m↪Fin r:=e.symm.toEmbedding.trans sub
      have ne:∀t,p t≠s i:=fun t eq=>(e.symm t).property (s.injective eq)
      have ok:h+paper724WholeRank1657 u F (s i) flip≤paperRawOwnerRank1716 u F (s i):=by rw [ow];have := small (s i);omega
      have whole:=paper724_one_original_low_owner_all_prefixes_really_gain_in_its_native_matrix1714
        u F (s i) layer.2 tx ty flip ok (fun j'=>pre j' flip (s i) (s i)) m mb p ne
      have good:=whole.1.comp e e.injective
      simpa only [p,sub,Function.comp_def,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,
        Function.Embedding.subtype_apply] using! good
    have sum:=(paper724_every_original_living_owner_in_the_real_sum_on_either_low_arm1724 s u F N M rad supp
       phi psi px py outside layer.2 tx ty flip ind).2
    calc n*(a+b-2-w)=∑_i:Fin n,(a+b-2-w):=by simp
         _≤∑i:Fin n,finrank ℂ (S⊓range (T (s i)).mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ)):=Finset.sum_le_sum (fun i _=>each (s i))
         _≤_:=sum
  rcases paper724_one_and_the_same_low_orientation_or_all_owners_genuinely_high1657 u F anchor pre with low|low|high
  · exact whenLow false low
  · exact whenLow true low
  · obtain ⟨e,ne,full⟩:=toPair u F anchor qs.1.2 layer.2 (by rw [ow];exact big) (high anchor) (fun j fl=>pre j fl anchor anchor)
    apply paired O u F N M w qs.2.2 inj rad supp layer.2 _ rw0
    intro i s ns
    exact ((pair i anchor s e ns ne).trans full).ge

#print axioms paper724_all_original_live_Hj_at_every_record_on_the_genuine_two_h_peak1728_both
end
end RectangularH3.PaperPencil
