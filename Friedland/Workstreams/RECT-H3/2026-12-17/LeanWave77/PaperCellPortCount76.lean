import PaperCellIncidenceCost76
open scoped BigOperators
namespace RectangularH3.Paper
open Module
section
variable {K V C A : Type*} [Field K] [AddCommGroup V] [Module K V]

def incidentSwap76 (H : A → C → Prop) :
    (Σ c, {i // H i c}) ≃ (Σ i, {c // H i c}) where
  toFun x := ⟨x.2.1,⟨x.1,x.2.2⟩⟩
  invFun x := ⟨x.2.1,⟨x.1,x.2.2⟩⟩
  left_inv := by rintro ⟨c,i,hi⟩; rfl
  right_inv := by rintro ⟨i,c,hc⟩; rfl

theorem marked_cell_cost76 [Fintype A] [Fintype C] [FiniteDimensional K V]
    (H : A → C → Prop) [DecidableRel H] (L g : ℕ)
    (hL : ∀ i : A, Fintype.card {c // H i c} = L)
    (f : ∀ c : C, ({i // H i c} × Fin g) → Module.Dual K V)
    (hf : ∀ c, LinearIndependent K (f c)) :
    finrank K (LinearMap.ker (cellEval76 (fun c => {i // H i c} × Fin g) f)) +
        Fintype.card A * L * g = Fintype.card C * finrank K V := by
  have hc := Fintype.card_congr (incidentSwap76 H)
  rw [Fintype.card_sigma,Fintype.card_sigma] at hc
  simp only [hL,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hc
  have h := cellEval_exact_cost76 (fun c => {i // H i c} × Fin g) f hf
  simp only [Fintype.card_prod,Fintype.card_fin,← Finset.sum_mul,hc] at h
  exact h
end
#print axioms marked_cell_cost76
end RectangularH3.Paper
