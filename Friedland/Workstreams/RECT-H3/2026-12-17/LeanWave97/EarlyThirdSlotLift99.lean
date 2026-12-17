import EarlyPureProductRank98

namespace RectangularH3.EarlyTransport46
open Matrix
variable {r k e c : ℕ}

/-- Specialize the same actual raw third factor at every repeated
evaluation label of one receiver. A repeated label may occur in many
products but must be assigned to one slot, as in SECOND_GAP §1. -/
theorem lift_actual_third_slots99
    (Q : Matrix (Fin c) (Fin e) ℂ)
    (L : Matrix (Fin e) (Fin c) ℂ) (hL : L * Q = 1)
    (label : Fin e × Fin k → Fin r)
    (consistent : ∀ a p, label a = label p → a.1 = p.1)
    (Y : Matrix (Fin r) (Fin k) ℂ) (list : Fin e → Fin k ↪ Fin r) :
    ∃ Z : Matrix (Fin r) (Fin c) ℂ,
      (fun a p : Fin e × Fin k => Y (list a.1 a.2) p.2 * (Z * Q) (label a) p.1) =
        pureSlottedProducts98 Y list := by
  classical
  let T : Matrix (Fin r) (Fin e) ℂ := fun i j =>
    if h : ∃ a, label a = i then
      if j = h.choose.1 then 1 else 0
    else 0
  refine ⟨T * L,?_⟩
  rw [Matrix.mul_assoc,hL,Matrix.mul_one]
  funext a p
  have h : ∃ q, label q = label a := ⟨a,rfl⟩
  have hj := consistent h.choose a h.choose_spec
  change _ * (if hh : ∃ q, label q = label a then
    if p.1 = hh.choose.1 then 1 else 0 else 0) = _
  simp only [dif_pos h,hj,pureSlottedProducts98,mul_ite,mul_one,mul_zero]

#print axioms lift_actual_third_slots99
end RectangularH3.EarlyTransport46
