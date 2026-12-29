import Source696
import Low690
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance
local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance

-- Paper724TrueLowArmGivesAllAliasedRankIncrementsForEitherPhysicalOrientation1712.lean
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial
noncomputable section
/-- Low arm of either orientation: an exact rank GAIN in the original
mixed matrix, not in an independently selected quotient. It gives the
full prefix length in addition to the true whole opposite-arm rank. -/
theorem paper724_real_low_arm_exact_all_prefix_gains_on_the_native_aliased_row_matrix1712
    {a b r h:ℕ}{O:Type}
    (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (o:Fin r)(flip:Bool)(T:Submodule ℂ (Fin r→ℂ))(A C:Fin r→T)
    (x:∀j,T.subtype (A j)=paper724WholeSourceArm1635 flip o j u F)
    (y:∀j,T.subtype (C j)=paper724WholeSourceArm1635 (!flip) o j u F)
    (az:A o=0)(cz:C o=0)
    (full:span ℂ (Set.range A)⊔span ℂ (Set.range C)=⊤)
    (room:h+paper724WholeRank1657 u F o flip≤finrank ℂ T)
    (uniform:∀(j:Fin (h+1))(s t:Fin j.val↪Fin r),(∀i,s i≠o)→(∀i,t i≠o)→
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o s)).map (eval (Sum.elim u F))).rank=
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o t)).map (eval (Sum.elim u F))).rank):
    ∀(j:ℕ),j≤h→∀(s:Fin j↪Fin r), (∀l,s l≠o)→
      let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip o t u F))
      let next:=fun l=>paper724WholeSourceArm1635 (!flip) o (s l) u F
      LinearIndependent ℂ (W.mkQ ∘ next) ∧
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o s)).map (eval (Sum.elim u F))).rank=
        paper724WholeRank1657 u F o flip+j:=by
  classical
  let I:={t:Fin r//t≠o}
  let aa:=fun t:I=>A t.val
  let cc:=fun t:I=>C t.val
  let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip o t u F))
  have aw:span ℂ (Set.range aa)=W.submoduleOf T:=by
    change span ℂ (Set.range (fun t:{t:Fin r//t≠o}=>A t.val))=_
    rw [paper724_removing_the_actual_zero_owner_preserves_full_arm1639 A o az,
      paper724_real_subspace_arm_span_is_the_ambient_physical_arm1649 T A]
    have pr:(T.subtype ∘ A)=(fun t=>paper724WholeSourceArm1635 flip o t u F):=funext x
    rw [pr]
  have inc:W≤T:=by
    apply span_le.mpr;rintro _ ⟨t,rfl⟩
    change paper724WholeSourceArm1635 flip o t u F ∈ T
    rw [←x t];exact (A t).property
  have room':h+finrank ℂ (span ℂ (Set.range aa))≤finrank ℂ T:=by
    rw [aw,(Submodule.submoduleOfEquivOfLe inc).finrank_eq]
    exact room
  have joint:span ℂ (Set.range aa)⊔span ℂ (Set.range cc)=⊤:=by
    change span ℂ (Set.range (fun t:{t:Fin r//t≠o}=>A t.val))⊔span ℂ (Set.range (fun t:{t:Fin r//t≠o}=>C t.val))=⊤
    rwa [paper724_removing_the_actual_zero_owner_preserves_full_arm1639 A o az,
      paper724_removing_the_actual_zero_owner_preserves_full_arm1639 C o cz]
  have sy:=paper724_intrinsic_off_owner_ranks_are_uniform_on_the_same_raw_record1652 u F o flip T A C x y az uniform
  intro j jh s ne
  dsimp only
  let p:Fin j↪I:=⟨fun l=>⟨s l,ne l⟩,fun _ _ eq=>s.injective (congrArg Subtype.val eq)⟩
  have li:=paper724_low_original_arm_supplies_all_other_true_projected_prefixes1655 aa cc h room' joint sy j jh p
  let phys:Fin j→T:=cc ∘ p
  have ind:finrank ℂ (span ℂ (Set.range ((W.submoduleOf T).mkQ ∘ phys)))=j:=by
    have q:=finrank_span_eq_card li
    change finrank ℂ (span ℂ (Set.range ((span ℂ (Set.range aa)).mkQ ∘ phys)))=Fintype.card (Fin j) at q
    rw [aw,Fintype.card_fin] at q; exact q
  have transfer:=paper724_normalizing_to_one_real_two_arm_image_preserves_projected_ranks1639 T W phys
  have reading:(T.subtype ∘ phys)=(fun l=>paper724WholeSourceArm1635 (!flip) o (s l) u F):=funext (fun l=>y (s l))
  have count:finrank ℂ (span ℂ (Set.range (W.mkQ ∘ (fun l=>paper724WholeSourceArm1635 (!flip) o (s l) u F))))=j:=by
    rw [←reading,←transfer];exact ind
  constructor
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    simpa only [Fintype.card_fin] using! count.symm
  · have eq:=paper724_projected_physical_peer_rank_reads_the_actual_mixed_probe1635 u F flip o s
    change _=paper724WholeRank1657 u F o flip+finrank ℂ (span ℂ (Set.range (W.mkQ ∘ (fun l=>paper724WholeSourceArm1635 (!flip) o (s l) u F)))) at eq
    rwa [count] at eq
end
end RectangularH3.PaperPencil

-- Paper724OneActualKernelVectorGivesTheFullLowArmGrowthAtAllOfItsOriginalPrefixes1714.lean
namespace RectangularH3.PaperPencil
open Module Matrix LinearMap Submodule MvPolynomial
noncomputable section
/-- There is no external T, A, C or operator assumption here: both arms
are the true maps reconstructed from one original kernel vector F. -/
theorem paper724_one_original_low_owner_all_prefixes_really_gain_in_its_native_matrix1714
    {a b r h:ℕ}{O:Type}[Fintype O]
    (u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)(o:Fin r)
    (Fker:((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0)
    (tx:span ℂ (Set.range (paperRawX1716 u))=⊤)(ty:span ℂ (Set.range (paperRawY1716 u))=⊤)
    (flip:Bool)(room:h+paper724WholeRank1657 u F o flip≤paperRawOwnerRank1716 u F o)
    (sym:∀(j:Fin (h+1))(s t:Fin j.val↪Fin r),(∀l,s l≠o)→(∀l,t l≠o)→
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o s)).map (eval (Sum.elim u F))).rank=
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o t)).map (eval (Sum.elim u F))).rank):
    ∀(j:ℕ),j≤h→∀(s:Fin j↪Fin r),(∀t,s t≠o)→
      let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip o t u F))
      let next:=fun l=>paper724WholeSourceArm1635 (!flip) o (s l) u F
      LinearIndependent ℂ (W.mkQ ∘ next) ∧
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o s)).map (eval (Sum.elim u F))).rank=
        paper724WholeRank1657 u F o flip+j:=by
  classical
  obtain ⟨X,Y,readX,readY,killX,killY,dim⟩:=high_origin_owner_span2227 u F Fker o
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
  let left:=fun i:Fin r=>A (paperRawX1716 u i)
  let right:=fun i:Fin r=>C (paperRawY1716 u i)
  have za:left o=0:=Subtype.ext killX
  have zc:right o=0:=Subtype.ext killY
  have lspan:span ℂ (Set.range left)=range A:=by
    change span ℂ (Set.range (A ∘ paperRawX1716 u))=range A
    rw [Set.range_comp,←Submodule.map_span,tx,Submodule.map_top]
  have rspan:span ℂ (Set.range right)=range C:=by
    change span ℂ (Set.range (C ∘ paperRawY1716 u))=range C
    rw [Set.range_comp,←Submodule.map_span,ty,Submodule.map_top]
  cases flip with
  | false =>
    apply paper724_real_low_arm_exact_all_prefix_gains_on_the_native_aliased_row_matrix1712 u F o false T left right la lcy za zc
    · rwa [lspan,rspan]
    · exact dim ▸ room
    · exact sym
  | true =>
    apply paper724_real_low_arm_exact_all_prefix_gains_on_the_native_aliased_row_matrix1712 u F o true T right left lcy la zc za
    · rwa [lspan,rspan,sup_comm]
    · exact dim ▸ room
    · exact sym
end
end RectangularH3.PaperPencil

-- Paper724GenuineOriginOrdersEveryLowArmPrefixOrAttainsRealTwoArmMinors1719.lean
namespace RectangularH3.PaperPencil
open Submodule Matrix LinearMap Module MvPolynomial RectangularH3.SharedSpine
noncomputable section
/-- On an arbitrary later test q, the genuine two-arm alternative is now
operative in BOTH branches: not merely small rank, but the injectivity
of every off-owner peer prefix modulo the genuine physical whole arm. -/
theorem paper724_original_low_arms_all_gain_or_each_has_a_real_two_h_mixed_source1719
    {a b c h mu p w:ℕ}{O:Type}[Fintype O]
    (ha:7≤a)(hab:a≤b)(hc:a+b-2+5≤c)(br:b≤expected a b c)(large:2*h≤w)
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
  obtain ⟨q1,n1,arms⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651 ha hab hc br
  obtain ⟨q2,n2,bothHigh⟩:=paper724_true_original_kernel_and_genuine_high_arm_ranks_supply_mixed_rank1656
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
end
end RectangularH3.PaperPencil

-- Paper724BothLowDirectionsGiveTheTrueJointAfterReadingTheRawAliasedMapAtTheSameF1721.lean
namespace RectangularH3.PaperPencil
open Submodule LinearMap Module Matrix MvPolynomial
noncomputable section
/-- The low side of 7.24 is a consumer of real contractions on either
axis of the *same* dy,dx,N,M,F, at their actual owner labels. -/
theorem paper724_either_genuine_low_arm_gives_the_same_native_aliased_joint1721
    {h a b r:ℕ}{K B R O:Type}[Fintype K][Fintype B][Fintype R][Fintype O]
    [DecidableEq K][DecidableEq B][DecidableEq R]
    (mark:K↪Fin r)(peer:K→Fin h↪K)(other:∀i j,peer i j≠i)
    (idx:K→(B⊕R)⊕(Fin h⊕Fin h)↪HighRealRows2227 K R B)
    (hi:∀i y,idx i (.inl (.inl y))=.inl (i,y))
    (hj:∀i x,idx i (.inl (.inr x))=.inr (.inl (x,i)))
    (hl:∀i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),other i j⟩))
    (hr:∀i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),Ne.symm (other i j)⟩))
    (dy:K→B→Fin b→ℂ)(dx:R→Fin a→ℂ)(u:HighS2135 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)(M:Matrix (Fin (a*b-r)) (Fin r) ℂ)
    (same:N*M=paperLiteralSupport1550 F)
    (flip:Bool)
    (gain:∀i:K,
      let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip (mark i) t u F))
      LinearIndependent ℂ (W.mkQ ∘ (fun j:Fin h=>paper724WholeSourceArm1635 (!flip) (mark i) (mark (peer i j)) u F))):
    let A:=((high_real_alias_poly2227 mark dy dx).map (eval u))*N
    (∀i,range (Matrix.of (fun (z:Fin (a*b-r))(l:(B⊕R)⊕(Fin h⊕Fin h))=>A (idx i l) z)).mulVecLin≤
      range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin) ∧
    Function.Injective ((highJointBlockPoly2227 idx A).map (eval (fun t=>M t.1 t.2))).mulVec:=by
  classical
  intro A
  refine ⟨paper_literal_four_aliases_in_original_owner_images mark peer other idx hi hj hl hr dy dx u N,?_⟩
  have back:(fun t:Fin r×(Fin a×Fin b)=>(N*ᵥ(M.col t.1)) t.2)=F:=by
    funext t;exact congrFun (congrFun same t.2) t.1
  let W(i:K):=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip (mark i) t u F))
  have rows (i:K)(sgn:Bool)(j:Fin h):
      (A*M).row (idx i (.inr (if sgn then Sum.inr j else Sum.inl j)))=
      paper724WholeSourceArm1635 sgn (mark i) (mark (peer i j)) u F:=by
    let off:Fin h→HighOff2227 K:=fun l=>if sgn then ⟨(i,peer i l),Ne.symm (other i l)⟩ else ⟨(peer i l,i),other i l⟩
    have eq:=high_raw_shared_support_read2227 mark dy dx u N M off
    erw [back,high_mixed_cell_read2227] at eq
    funext t
    have one:=congrFun (congrFun eq j) t
    cases sgn with
    | false => change (A*M) (idx i (.inr (.inl j))) t=_;rw [hl];exact one
    | true => change (A*M) (idx i (.inr (.inr j))) t=_;rw [hr];exact one
  apply paper724_either_local_full_arm_quotient_generates_actual_joint_injectivity1720 peer other idx hi hj hl hr A M W flip
  · intro i j;rw [rows];exact subset_span ⟨mark (peer i j),rfl⟩
  · intro i
    have eq:(fun j:Fin h=>(A*M).row (idx i (.inr (if flip then Sum.inl j else Sum.inr j))))=
        (fun j:Fin h=>paper724WholeSourceArm1635 (!flip) (mark i) (mark (peer i j)) u F):=by
      funext j;cases flip
      · exact rows i true j
      · exact rows i false j
    rw [eq];exact gain i
end
end RectangularH3.PaperPencil
