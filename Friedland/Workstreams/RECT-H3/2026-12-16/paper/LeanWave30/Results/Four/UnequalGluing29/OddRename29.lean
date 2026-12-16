import OddLift29

/-! Identify two a priori different coefficient spaces by cardinality.
Coordinates are transported in opposite directions on forms and vectors. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open scoped BigOperators
variable {m n l : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
variable (d : P ≃ Q)

theorem read_move (y : P → ℂ) (f : Q → ℂ) :
    read y (f ∘ d)=read (y ∘ d.symm) f := by
  simpa [read,Function.comp_apply] using Equiv.sum_comp d (fun r => y (d.symm r)*f r)

theorem sample_move (z : Fin l → ℂ) (y : P → ℂ) (f : Fin l → Q → ℂ) :
    sample z y (fun r => f r ∘ d)=sample z (y ∘ d.symm) f := by
  simp only [sample,read_move]

omit [Fintype P] [Fintype Q] in
theorem clear {I : Type*} (f : I → Q → ℂ) (h : (fun r => f r ∘ d)=0) : f=0 := by
  funext r v
  obtain ⟨x,rfl⟩ := d.surjective v
  exact congrFun (congrFun h r) x

theorem rename {t : Fin m → ℂ} {T : Fin n → ℂ} {z : Fin m → Fin l → ℂ}
    {u : ℕ} {y : Fin m → P → ℂ} {Y : Fin n → P → ℂ} (h : Dual t T z u y Y) :
    Dual t T z u (fun i => y i ∘ d.symm) (fun i => Y i ∘ d.symm) := by
  intro f g A hr hf hg ha
  obtain ⟨h₀,h₁,h₂⟩ := h (fun r => f r ∘ d) (fun r => g r ∘ d) (fun i => A i ∘ d)
    (fun r i => by rw [read_move,read_move];exact hr r i)
    (fun i => by rw [sample_move];exact hf i)
    (fun i => by rw [sample_move];exact hg i)
    (fun i j => by rw [sample_move,read_move];exact ha i j)
  exact ⟨clear d f h₀,clear d g h₁,clear d A h₂⟩

#print axioms rename
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
