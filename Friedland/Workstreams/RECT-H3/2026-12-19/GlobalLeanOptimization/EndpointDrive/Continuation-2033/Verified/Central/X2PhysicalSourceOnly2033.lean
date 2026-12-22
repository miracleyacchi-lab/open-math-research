import X2CotypeFixedSourceSlots1702
import X2JointFrameAvoidance0245

namespace RectangularH3.X2
open Matrix Module LinearMap Submodule

variable {K B T J A D U E H VN VO VV : Type} [Field K] [Infinite K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype A] [Fintype D] [Fintype U] [Fintype E]

local notation "F" => (B ⊕ T)

/-- Obtain the original source determinant from the literal W, W′ and
physical star diagonal, independently of global (77) or any Y witness.
No generic native kernel condition is assumed for this source seed. -/
theorem x2_physical_source_only2033
    (s d : F → K) (z : F → J → K) (anchor : K) (star : T)
    (WB : Matrix B A K) (WP : Matrix A D K) (WC : Matrix A H K)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (hs : ∀ i : B,s (.inl i) ≠ s (.inr star))
    (hw : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB).col)
    (hwp : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB * WP).col)
    (hDs : Function.Injective (markedPhysicalDiagonal1352 s (s (.inr star)))) :
    let W := Submodule.span K (Set.range (cotypeBasicLift1444 (T:=T) WB).col)
    let S := (Submodule.span K (Set.range (cotypeBasicLift1444 (T:=T) WB * WP).col)).map
      (markedPhysicalDiagonal1352 s (s (.inr star)))
    Disjoint S W →
    ∃ t : CotypeOwnerSlot1444 B T J A D U E H VN VO VV → K,
      (cotypeOwnerSource1444 t star e).det ≠ 0 ∧
      (∀ i,t (.slope i)=s i) ∧ (∀ i,t (.speed i)=d i) ∧
      (∀ i j,t (.third i j)=z i j) ∧ t .anchor = anchor := by
  classical
  intro W S hDis
  have hW : finrank K W = Fintype.card A := finrank_span_eq_card hw
  have hS : finrank K S = Fintype.card D := by
    change finrank K ((Submodule.span K _).map _) = _
    rw [← (Submodule.equivMapOfInjective _ hDs _).finrank_eq]
    exact finrank_span_eq_card hwp
  have hF : finrank K (F → K) =
      Fintype.card A + (Fintype.card D + Fintype.card U) + Fintype.card E := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_congr e]
    simp only [Fintype.card_sum,Nat.add_assoc]
  have hSW := Submodule.finrank_sup_add_finrank_inf_eq S W
  rw [hDis.eq_bot,finrank_bot,add_zero,hS,hW] at hSW
  obtain ⟨O,hSO,hO,hOW⟩ := extend_prescribed_intersections_0245 S (fun _ : Unit => W)
    (Fintype.card U) (fun _ => by omega)
  have hOW' : Disjoint W O := by
    apply Disjoint.symm
    rw [disjoint_iff,hOW (),hDis.eq_bot]
  have hDo (i : D) : markedPhysicalDiagonal1352 s (s (.inr star))
      ((cotypeBasicLift1444 (T:=T) WB * WP).col i) ∈ O :=
    hSO ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  obtain ⟨t,ht,_,_,hl,hd,hz,_,_,_,ha⟩ :=
    x2_cotype_fixed_source_slots1702 (VN:=VN) (VO:=VO) (VV:=VV)
      s d z anchor star WB WP WC W O hs (fun i => Submodule.subset_span ⟨i,rfl⟩)
      hDo hw hwp hOW' e (by rw [hO,hS])
  exact ⟨t,ht,hl,hd,hz,ha⟩

#print axioms x2_physical_source_only2033
end RectangularH3.X2
