import X2JointFrameAvoidance0245
import Mathlib.Tactic.FinCases

namespace RectangularH3.X2
open Module Submodule

variable {K H : Type*} [Field K] [Infinite K]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- The *same* outgoing plane preserves the prescribed primary
intersection S and spans jointly with the receiver. The latter supplies
g's Next chart even though the original choice of Out belonged to i.
The rank threshold is dim(Ug+S)≥dim Ui, exactly the dual form of the
needed projected-rank budget, and no physical owner frame is moved. -/
theorem x2_fixed_outgoing_receiver_collision_next1059
    (Ui Ug Next S : Submodule K H) (hS : S ≤ Ui)
    (hDis : Disjoint S (Ug ⊓ Next))
    (hBudget : finrank K S + finrank K (Ug ⊓ Next : Submodule K H) ≤ finrank K Ui)
    (hRank : finrank K Ui ≤ finrank K (Ug ⊔ S : Submodule K H)) :
    ∃ Out : Submodule K H, S ≤ Out ∧
      finrank K Out = finrank K S + (finrank K H - finrank K Ui) ∧
      Out ⊓ Ui = S ∧ Out ⊔ Ui = ⊤ ∧ Out ⊔ Ug = ⊤ ∧
      Disjoint (Ug ⊓ Out) (Ug ⊓ Next) := by
  let A : Submodule K H := Ug ⊔ S
  have hRankA : finrank K Ui ≤ finrank K A := hRank
  let T : Submodule K A := S.comap A.subtype
  have hSA : S ≤ A := le_sup_right
  have hTS : T.map A.subtype = S := by
    change (S.comap A.subtype).map A.subtype = S
    rw [Submodule.map_comap_subtype,inf_of_le_right hSA]
  have hTD : finrank K T = finrank K S := by
    rw [← hTS,Submodule.finrank_map_subtype_eq]
  have hSU := Submodule.finrank_mono hS
  have hUi := Submodule.finrank_le Ui
  obtain ⟨L,hTL,hL,_⟩ := extend_prescribed_intersections_0245 T
    (fun _ : Unit => (⊥ : Submodule K A)) (finrank K Ui - finrank K S)
    (fun _ => by rw [sup_bot_eq,hTD]; omega)
  let V : Submodule K H := L.map A.subtype
  have hSV : S ≤ V := by rw [← hTS]; exact Submodule.map_mono hTL
  have hVA : V ≤ A := by
    rintro x ⟨y,_,rfl⟩
    exact y.property
  have hV : finrank K V = finrank K Ui := by
    change finrank K (L.map A.subtype) = _
    rw [Submodule.finrank_map_subtype_eq,hL,hTD]
    omega
  let P : Fin 3 → Submodule K H := ![Ui,V,Ug ⊓ Next]
  obtain ⟨Out,hOutS,hOut,hP⟩ := extend_prescribed_intersections_0245 S P
    (finrank K H - finrank K Ui) (fun q => by
      fin_cases q
      · change finrank K (S ⊔ Ui : Submodule K H) + _ ≤ _
        rw [sup_of_le_right hS]
        omega
      · change finrank K (S ⊔ V : Submodule K H) + _ ≤ _
        rw [sup_of_le_right hSV,hV]
        omega
      · change finrank K (S ⊔ (Ug ⊓ Next) : Submodule K H) + _ ≤ _
        have hh := Submodule.finrank_add_le_finrank_add_finrank S (Ug ⊓ Next)
        omega)
  have hO₁ : Out ⊓ Ui = S := (hP 0).trans (inf_of_le_left hS)
  have hO₂ : Out ⊓ V = S := (hP 1).trans (inf_of_le_left hSV)
  have hO₃ : Out ⊓ (Ug ⊓ Next) = ⊥ := (hP 2).trans hDis.eq_bot
  have hVol₁ := Submodule.finrank_sup_add_finrank_inf_eq Out Ui
  have hVol₂ := Submodule.finrank_sup_add_finrank_inf_eq Out V
  rw [hO₁,hOut] at hVol₁
  rw [hO₂,hOut,hV] at hVol₂
  have hSup₁ : Out ⊔ Ui = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hSup₂ : Out ⊔ V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hInc : V ≤ Out ⊔ Ug := by
    apply hVA.trans
    exact sup_le le_sup_right (hOutS.trans le_sup_left)
  have hTop : Out ⊔ Ug = ⊤ := top_unique (by rw [← hSup₂]; exact sup_le le_sup_left hInc)
  refine ⟨Out,hOutS,hOut,hO₁,hSup₁,hTop,Submodule.disjoint_def.mpr ?_⟩
  intro x hx hy
  have hmem : x ∈ Out ⊓ (Ug ⊓ Next) := ⟨hx.2,hy⟩
  rw [hO₃] at hmem
  exact hmem

#print axioms x2_fixed_outgoing_receiver_collision_next1059
end RectangularH3.X2
