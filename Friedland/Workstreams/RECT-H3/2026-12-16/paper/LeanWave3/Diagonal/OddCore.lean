import OddGlue
namespace RectangularH3.ShortJoint
noncomputable section
open scoped BigOperators
variable {A C O : Type*} [Fintype O] {b : ℕ}
def coreY (y : O → Fin b → ℂ) : O ⊕ Fin b → Fin b → ℂ :=
  Sum.elim y (fun h j => if h=j then 1 else 0)
def coreZ (z : O → C → ℂ) : O ⊕ Fin b → C ⊕ Bool → ℂ
  | .inl t,.inl l => z t l
  | .inr h,.inr e => graph e h
  | _,_ => 0

theorem core_slot (x : O → A → ℂ) (y : O → Fin b → ℂ) (z : O → C → ℂ)
    (hc : ∀ T : A → Fin b → C → ℂ, ∃ u : O → A → ℂ, ∃ v : O → Fin b → ℂ,
      ∃ w : O → C → ℂ, ∀ i j l,
        T i j l = ∑ t, (u t i * (y t j * z t l) +
          x t i * (v t j * z t l) + x t i * (y t j * w t l)))
    (hd : ∀ F : Fin b → A → ℂ, ∃ f : O → Bool → ℂ, ∀ j i,
      (∑ t, (f t true - slope j * f t false) * (y t j * x t i)) = F j i) :
    LocalSpan x (coreY y) (coreZ z) := by
  classical
  intro T
  obtain ⟨u,v,w,hu⟩ := hc (fun i j l => T i j (.inl l))
  obtain ⟨f,hf⟩ := hd (fun j i => T i j (.inr true) - slope j * T i j (.inr false))
  let B i j e := ∑ t, x t i * (y t j * f t e)
  let g j i := T i j (.inr false) - B i j false
  refine ⟨Sum.elim u g,v,fun t => Sum.elim (w t) (f t),?_⟩
  intro i j l
  rw [Fintype.sum_sum_type]
  cases l with
  | inl l =>
    simpa [coreY,coreZ,Finset.sum_add_distrib,add_assoc] using hu i j l
  | inr e =>
    simp only [coreY,coreZ,Sum.elim_inr,Sum.elim_inl,mul_zero,Finset.sum_const_zero,
      zero_add]
    have he : (∑ h : Fin b, g h i * ((if h = j then 1 else 0) * graph e h)) =
      g j i * graph e j := by
      rw [Fintype.sum_eq_single j]
      · simp
      · intro h hne; simp [hne]
    rw [he]
    change T i j (.inr e) = g j i * graph e j + B i j e
    cases e with
    | false => simp [graph,g]
    | true =>
      have hh : B i j true - slope j * B i j false =
          T i j (.inr true) - slope j * T i j (.inr false) := by
        unfold B
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← hf j i]
        apply Finset.sum_congr rfl
        intro t _
        ring
      simp only [graph,↓reduceIte,g]
      linear_combination -hh
#print axioms core_slot
end
end RectangularH3.ShortJoint
