import AxisSplitDiagonal

/-! Padding is confined to a dimension count on tests. There are no
new formal rows or extra columns in a Gale map. -/
namespace RectangularH3.AxisGraph.Split
open Module Submodule
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
variable [Module.Finite ℂ V] {s z : ℕ}

theorem prod_rank {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (P : Submodule ℂ V) (Q : Submodule ℂ W) :
    finrank ℂ (P.prod Q) = finrank ℂ P + finrank ℂ Q := by
  let e : ↥(P.prod Q) ≃ₗ[ℂ] (↥P × ↥Q) :=
    { toFun := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
      invFun := fun x => ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,Module.finrank_prod]

theorem padded (P K : I → Submodule ℂ V)
    (hP : ∀ i, finrank ℂ (P i) ≤ s) (hz : ∀ i, s ≤ finrank ℂ (P i)+z)
    (hD : ∀ i, Disjoint (P i) (K i))
    (hX : ∀ i j, i≠j → ¬ Disjoint (P i) (K j)) :
    Fintype.card I ≤ (finrank ℂ V+z).choose s := by
  let W := Fin z → ℂ
  have hw : finrank ℂ W = z := by simp [W]
  have hh (i : I) : ∃ U : Submodule ℂ W, finrank ℂ U=s-finrank ℂ (P i) := by
    have h : s-finrank ℂ (P i) ≤ finrank ℂ W := by have := hz i; omega
    obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank h
    exact ⟨Submodule.span ℂ (Set.range f), (finrank_span_eq_card hf).trans (Fintype.card_fin _)⟩
  choose U hu using hh
  rw [← hw,← Module.finrank_prod]
  apply diagonal (fun i => (P i).prod (U i)) (fun i => (K i).prod (⊥ : Submodule ℂ W))
  · intro i
    rw [prod_rank,hu,Nat.add_sub_of_le (hP i)]
  · intro i
    apply Submodule.disjoint_def.mpr
    rintro ⟨x,y⟩ hx hk
    exact Prod.ext (Submodule.disjoint_def.mp (hD i) x hx.1 hk.1)
      hk.2
  · intro i j hij H
    apply hX i j hij
    apply Submodule.disjoint_def.mpr
    intro x hx hk
    exact congrArg Prod.fst (Submodule.disjoint_def.mp H (x,0) ⟨hx,(U i).zero_mem⟩
      ⟨hk,Submodule.zero_mem _⟩)

#print axioms padded
end RectangularH3.AxisGraph.Split
