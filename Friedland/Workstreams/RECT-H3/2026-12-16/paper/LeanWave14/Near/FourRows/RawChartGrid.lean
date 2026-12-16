import RawChartAnnihilator
import ProbeGrid

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section

private theorem four_basis_span :
    Submodule.span ℂ ({axis (0 : Fin 4),axis 1,axis 2,axis 3} : Set (Fin 4 → ℂ)) = ⊤ := by
  have e : pAxis (P:=Fin 4) = axis := rfl
  rw [← e]
  suffices hs : Set.range (pAxis (P:=Fin 4)) = {pAxis 0,pAxis 1,pAxis 2,pAxis 3} by
    rw [← hs]; exact p_axis_span
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · intro h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

/-- Literal integer-grid target, conditional only on the chart geometry
and the stated H witness for a three-pure-mark allocation. -/
theorem four_first_gap_of_raw_chart {b : ℕ} {T : Type*} 
    (I : Fin b → Fin (b+3) → ℂ) (W : Fin 3 → Fin (b+3) → ℂ)
    (Z : Option (Fin b) → Fin (b+3) → ℂ) (recv : Fin 3 → T → Option (Fin b))
    (lam : Fin b → ℂ) (hLam : Function.Injective lam)
    (s : Option (Fin b) → ℂ) (hs : Function.Injective s)
    (hG : ∀ k, Contact.Generic (MarkBlock (recv k) s lam))
    (hzMark : ∀ k i, Z (recv k i) - W k ∈ Submodule.span ℂ (Set.range I))
    (hTop : Submodule.span ℂ (Set.range I ∪ Set.range W) = ⊤)
    (color : Fin b → Fin 2) (hWitness : ∃ v, HKills color s v)
    (π : (Fin (b+3) → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (S : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (b+3) → ℂ))
    (hS : Function.RightInverse S π) (hz : π.ker ≤ Submodule.span ℂ (Set.range Z))
    (hI : ∀ p, π (I p) = pAxis (color p)) :
    GridSpan 4 b (b+3) (2*b+1) := by
  obtain ⟨v,hv⟩ := raw_chart_annihilator (axis 0) (axis 1) (axis 2) (axis 3)
    four_basis_span I W Z recv lam hLam s hs hG hzMark hTop color hWitness π S hS hz hI
  let L := Fin b ⊕ Option (Fin b)
  let e : L ≃ Fin (2*b+1) := Fintype.equivFinOfCardEq (by
    simp [L,Fintype.card_sum,Fintype.card_option]
    omega)
  let x : L → Fin 4 → ℂ := Sum.elim (fun p => axis 1+lam p • axis 0)
    (fun j => axis 2+s j • axis 3+sharedV v j • axis 0)
  let y : L → Fin b → ℂ := Sum.elim pAxis (sharedRel v)
  let z : L → Fin (b+3) → ℂ := Sum.elim I Z
  apply probe_grid (x ∘ e.symm) (y ∘ e.symm) (z ∘ e.symm)
  intro F h
  have hx : Annihilates F x y z := by
    refine ⟨?_,?_,?_⟩
    · intro k t; simpa using h.armA (e k) t
    · intro k t; simpa using h.armB (e k) t
    · intro k t; simpa using h.armC (e k) t
  exact hv F
    ⟨fun p t => hx.armA (.inl p) t, fun p t => hx.armB (.inl p) t, fun p t => hx.armC (.inl p) t⟩
    ⟨fun j t => hx.armA (.inr j) t, fun j t => hx.armB (.inr j) t, fun j t => hx.armC (.inr j) t⟩

#print axioms four_first_gap_of_raw_chart
end
end RectangularH3.OneSided
