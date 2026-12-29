import Dual694
import Pick695
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

-- Paper724OneOriginalOwnerWithTwoHighArmsHasActualMixedRankTwiceTheTruePeerCount1654.lean
namespace RectangularH3.PaperPencil
open Module LinearMap Matrix Submodule MvPolynomial
noncomputable section
/-- The actual mixed matrix, not just a cardinality or a replacement
matrix, has rank 2h at one original owner with two high arms. Marked
quotient/wedge and native mixed rank uniformity are kept at the supplied
u,F. The next layer supplies them by the single genuine open. -/
theorem paper724_both_high_original_arms_at_one_raw_record_give_true_mixed_rank1654
    {a b r h:ℕ}{O:Type}(u:PaperRawPairVars1716 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (o:Fin r)(T:Submodule ℂ (Fin r→ℂ))
    (A:(Fin a→ℂ)→ₗ[ℂ]T)(C:(Fin b→ℂ)→ₗ[ℂ]T)
    (x:∀j,T.subtype (A (paperRawX1716 u j))=paper724WholeSourceArm1635 false o j u F)
    (y:∀j,T.subtype (C (paperRawY1716 u j))=paper724WholeSourceArm1635 true o j u F)
    (az:A (paperRawX1716 u o)=0)(cz:C (paperRawY1716 u o)=0)
    (total:range A⊔range C=⊤)(highA:h≤finrank ℂ (range A))(highC:h≤finrank ℂ (range C))
    (w:2*h≤finrank ℂ T)(tx:span ℂ (Set.range (paperRawX1716 u))=⊤)
    (ty:span ℂ (Set.range (paperRawY1716 u))=⊤)
    (wedge:∀N:Submodule ℂ T,(¬range A≤N)→(¬range C≤N)→1<finrank ℂ (T⧸N)→
      ∃k:{k:Fin r//k≠o},LinearIndependent ℂ
        (N.mkQ ∘ (![A (paperRawX1716 u k.val),C (paperRawY1716 u k.val)]:Fin 2→T)))
    (uniform:∀(j:Fin (h+1))(flip:Bool)(s t:Fin j.val↪Fin r),(∀l,s l≠o)→(∀l,t l≠o)→
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o s)).map (eval (Sum.elim u F))).rank=
      ((high_mixed_cell_probe2227 (paper724trueMixedArmTags1633 flip o t)).map (eval (Sum.elim u F))).rank):
    ∃e:Fin h↪Fin r,(∀k,e k≠o) ∧
      ((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin h=>(e j,o)) (fun j:Fin h=>(o,e j)))).map
        (eval (Sum.elim u F))).rank=2*h:=by
  classical
  let I:={k:Fin r//k≠o}
  let L:=fun j:Fin r=>A (paperRawX1716 u j)
  let R:=fun j:Fin r=>C (paperRawY1716 u j)
  let la:=fun j:I=>L j.val
  let rc:=fun j:I=>R j.val
  have left:span ℂ (Set.range la)=range A:=(paper724_basis_and_off_owner_marks_span_the_true_unchanged_arm1649 A _ o az tx).1
  have right:span ℂ (Set.range rc)=range C:=(paper724_basis_and_off_owner_marks_span_the_true_unchanged_arm1649 C _ o cz ty).1
  have ir:=paper724_intrinsic_off_owner_ranks_are_uniform_on_the_same_raw_record1652 u F o false T L R x y az (fun j=>uniform j false)
  have il:=paper724_intrinsic_off_owner_ranks_are_uniform_on_the_same_raw_record1652 u F o true T R L y x cz (fun j=>uniform j true)
  obtain ⟨p,ind⟩:=paper724_both_high_physical_arms_have_one_complete_independent_peer_family1636 la rc h w
    (by rwa [left]) (by rwa [right]) (by rwa [left,right]) ir il
    (fun N la0 rc0 rem=>wedge N (left ▸ la0) (right ▸ rc0) rem)
  let e:Fin h↪Fin r:=p.trans (Function.Embedding.subtype _)
  let vec:=fun v:Fin h×Fin 2=>(![la (p v.1),rc (p v.1)]:Fin 2→T) v.2
  have li:LinearIndependent ℂ (T.subtype ∘ vec):=ind.map' T.subtype T.ker_subtype
  let labels:Fin h⊕Fin h→Fin h×Fin 2:=Sum.elim (fun i=>(i,0)) (fun i=>(i,1))
  have inj:Function.Injective labels:=by
    rintro (i|i) (j|j) eq <;> simp [labels] at eq ⊢ <;> assumption
  let tag:=Sum.elim (fun j:Fin h=>(e j,o)) (fun j:Fin h=>(o,e j))
  let B:=(high_mixed_cell_probe2227 tag).map (eval (Sum.elim u F))
  have read:B.row=(T.subtype ∘ vec) ∘ labels:=by
    funext j l
    rw [show B=_ from high_mixed_cell_read2227 tag u F]
    rcases j with j|j
    · exact (congrFun (x (e j)) l).symm
    · exact (congrFun (y (e j)) l).symm
  have basis:LinearIndependent ℂ B.row:=read.symm ▸ (li.comp labels inj)
  refine ⟨e,fun j=>(p j).property,?_⟩
  change B.rank=2*h
  rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card basis,Fintype.card_sum,Fintype.card_fin,two_mul]
end
end RectangularH3.PaperPencil

-- Paper724TheOriginalKernelSuppliesBothActualArmsAndTheirJointRankAtOneOwner1656.lean
namespace RectangularH3.PaperPencil
open Module LinearMap Matrix Submodule MvPolynomial
noncomputable section
/-- Both-high part of the V24 mixed fibre: actual X,Y maps, the joint
physical ambient of dimension w, and both diagonal zeros come from
F on the true kernel layer. Quantifying over all later u,F preserves
the original marks-first order. -/
theorem paper724_true_original_kernel_and_genuine_high_arm_ranks_supply_mixed_rank1656
    {a b c h:ℕ}{O:Type}[Fintype O](ha:7≤a)(hab:a≤b)(hc:a+b-2+5≤c)(br:b≤expected a b c):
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
  obtain ⟨q,nq,guard⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651 ha hab hc br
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
end
end RectangularH3.PaperPencil
