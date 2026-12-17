import EarlyFrozenThirdSlot97

namespace RectangularH3.EarlyTransport46
open Matrix
variable {r k e c : ℕ}

/-- Preserve the original raw head third factors and specify each selected
exterior third factor itself, before any multiplication by a middle row. -/
theorem frozen_actual_third_axes102
    (G : Matrix (Fin c) (Fin e) ℂ)
    (L : Matrix (Fin e) (Fin c) ℂ) (hL : L * G = 1)
    (Z₀ : Matrix (Fin r) (Fin c) ℂ)
    (tag : Fin e × Fin k → Fin r)
    (consistent : ∀ a p, tag a = tag p → a.1 = p.1) :
    ∃ Z : Matrix (Fin r) (Fin c) ℂ,
      (∀ i, i ∉ Set.range tag → Z i = Z₀ i) ∧
      ∀ a j, (Z * G) (tag a) j = if j = a.1 then 1 else 0 := by
  classical
  let T : Matrix (Fin r) (Fin e) ℂ := fun i j =>
    if h : ∃ a, tag a = i then
      if j = h.choose.1 then 1 else 0
    else (Z₀ * G) i j
  let Z := Z₀ + (T - Z₀ * G) * L
  have he : Z * G = T := by
    change (Z₀ + (T - Z₀ * G) * L) * G = T
    rw [Matrix.add_mul,Matrix.mul_assoc _ L G,hL,Matrix.mul_one,add_sub_cancel]
  refine ⟨Z,?_,fun a j => ?_⟩
  · intro i hi
    funext j
    change Z₀ i j + ((T - Z₀ * G) * L) i j = Z₀ i j
    suffices h : ((T - Z₀ * G) * L) i j = 0 by rw [h,add_zero]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro p _
    have ht : T i p = (Z₀ * G) i p := dif_neg hi
    change (T i p - (Z₀ * G) i p) * L p j = 0
    rw [ht,sub_self,zero_mul]
  · rw [he]
    have h : ∃ p, tag p = tag a := ⟨a,rfl⟩
    have hp := consistent h.choose a h.choose_spec
    change (if h' : ∃ p, tag p = tag a then
        if j = h'.choose.1 then 1 else 0 else _) = _
    rw [dif_pos h,hp]

#print axioms frozen_actual_third_axes102
end RectangularH3.EarlyTransport46
