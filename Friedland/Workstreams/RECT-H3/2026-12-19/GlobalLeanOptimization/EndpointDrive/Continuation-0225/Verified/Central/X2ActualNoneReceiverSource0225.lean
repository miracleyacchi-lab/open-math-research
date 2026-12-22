import X2CotypeFixedStarlessOwner2253
import X2JointFrameAvoidance0245

namespace RectangularH3.X2
open Matrix Module Submodule LinearMap

variable {K B T J A D U E H N V₁ V₂ V₃ : Type} [Field K] [Infinite K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype A] [Fintype D] [IsEmpty D] [Fintype U] [Fintype E]
local notation "F" => (B ⊕ T)
local notation "CN" => ((N ↪ (V₃ ⊕ V₁)) × (V₃⊕V₁))
local notation "CO" => ((N ↪ (V₃ ⊕ V₂)) × (V₃⊕V₂))
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H CN CO V₃

/-- A full source for the literal none owner, with its exact fixed slot
equivalence. The source W is supported on original basic coordinates;
the outgoing source complement is genuinely disjoint and of the required
dimension. There is no extra-point selector, even if the whole extra
roster is empty. -/
theorem x2_actual_none_receiver_source0225
    (s d : F→K) (z : F→J→K) (anchor : K)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) (hBasic : Fintype.card A≤Fintype.card B) :
    ∃ t : Slot→K, (cotypeStarlessOwnerSource2253 t e).det≠0 ∧
      (∀ l,t (.slope l)=s l) ∧ (∀ l,t (.speed l)=d l) ∧
      (∀ l j,t (.third l j)=z l j) ∧ t .anchor=anchor := by
  classical
  obtain ⟨a : A ↪ B⟩ := Function.Embedding.nonempty_of_card_le hBasic
  let ā : A ↪ F := a.trans ⟨Sum.inl,Sum.inl_injective⟩
  let WB : Matrix B A K := fun i j => (Pi.single (a j) (1 : K) : B → K) i
  let WL := cotypeBasicLift1444 (T:=T) WB
  have hCols : WL.col = fun j => Pi.basisFun K F (ā j) := by
    funext j l
    cases l <;> simp [WL,cotypeBasicLift1444,Matrix.col,WB,Pi.basisFun_apply,Pi.single_apply,ā]
  have hLI : LinearIndependent K WL.col := by
    rw [hCols]
    exact (Pi.basisFun K F).linearIndependent.comp _ ā.injective
  let W := Submodule.span K (Set.range WL.col)
  have hW : finrank K W = Fintype.card A := finrank_span_eq_card hLI
  have hF : finrank K (F→K) = Fintype.card A+Fintype.card U+Fintype.card E := by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_congr e]
    simp only [Fintype.card_sum,Fintype.card_eq_zero,zero_add,Nat.add_assoc]
  obtain ⟨O,_,hO,hInf⟩ := extend_prescribed_intersections_0245
    (⊥ : Submodule K (F→K)) (fun _ : Unit => W) (Fintype.card U) (by
      intro i
      change finrank K ↥((⊥ : Submodule K (F→K)) ⊔ W)+Fintype.card U≤finrank K (F→K)
      rw [bot_sup_eq,hW,hF]
      omega)
  have hDis : Disjoint W O := by
    apply Disjoint.symm
    rw [disjoint_iff]
    simpa only [bot_inf_eq] using hInf ()
  have hOut : Fintype.card D + Fintype.card U = finrank K O := by
    simpa only [finrank_bot,Fintype.card_eq_zero,zero_add] using hO.symm
  let WP : Matrix A D K := 0
  let WC : Matrix A H K := 0
  obtain ⟨RO,RR,hS,_,_⟩ := x2_cotype_starless_source2253 WB WP
    (cotypeBasicCleared1419 (s ∘ Sum.inl) anchor) W O hLI
    (fun j=>subset_span ⟨j,rfl⟩) hDis e hOut
  let t : Slot→K := x2CotypeLiteralSourceSlots1741 s d z anchor WB WP WC RO RR
  exact ⟨t,hS,fun _=>rfl,fun _=>rfl,fun _ _=>rfl,rfl⟩

#print axioms x2_actual_none_receiver_source0225
end RectangularH3.X2
