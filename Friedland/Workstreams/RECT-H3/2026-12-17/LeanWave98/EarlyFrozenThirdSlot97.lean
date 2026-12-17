import EarlyThirdSlotLift99

namespace RectangularH3.EarlyTransport46

open Matrix

/-- SECOND_GAP §1 raw receiving specialization preserving the actual third
quotient chart. Only selected exterior evaluations are moved. Every
nonselected original raw vector (in particular all disjoint own and incoming
vectors defining Q) is unchanged. Repeated evaluations use the same label. -/
theorem lift_actual_third_preserving97 {r k e c : ℕ}
    (Q : Matrix (Fin c) (Fin e) ℂ)
    (L : Matrix (Fin e) (Fin c) ℂ) (hL : L * Q = 1)
    (Z₀ : Matrix (Fin r) (Fin c) ℂ)
    (label : Fin e × Fin k → Fin r)
    (aligned : ∀ a p, label a = label p → a.1 = p.1)
    (Y : Matrix (Fin r) (Fin k) ℂ) (list : Fin e → Fin k ↪ Fin r) :
    ∃ Z : Matrix (Fin r) (Fin c) ℂ,
      (∀ i, i ∉ Set.range label → Z i = Z₀ i) ∧
      (fun a p : Fin e × Fin k => Y (list a.1 a.2) p.2 * (Z * Q) (label a) p.1) =
        pureSlottedProducts98 Y list := by
  classical
  obtain ⟨W,hW⟩ := lift_actual_third_slots99 Q L hL label aligned Y list
  let Z : Matrix (Fin r) (Fin c) ℂ := fun i j =>
    if i ∈ Set.range label then W i j else Z₀ i j
  refine ⟨Z,?_,?_⟩
  · intro i hi
    funext j
    exact if_neg hi
  · have keep (a : Fin e × Fin k) (j : Fin e) : (Z*Q) (label a) j = (W*Q) (label a) j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      change (if label a ∈ Set.range label then W (label a) i else Z₀ (label a) i) * Q i j = _
      rw [if_pos (Set.mem_range_self a)]
    funext a p
    rw [keep]
    exact congrFun (congrFun hW a) p

#print axioms lift_actual_third_preserving97
end RectangularH3.EarlyTransport46
