import ElevenLiftingSurjective

namespace RectangularH3.ElevenCore

def fourSlots (B T : ℕ) (h : 4*T ≤ B) : Fin T × Fin 4 ↪ Fin B where
  toFun p := ⟨4*p.1.val+p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  inj' := by
    intro p q he
    have hv := congrArg Fin.val he
    change 4*p.1.val+p.2.val = 4*q.1.val+q.2.val at hv
    have hp := p.2.isLt
    have hq := q.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> omega

theorem fourSlots_capacity (b : ℕ) (hb : 70 ≤ b) :
    4*((b-6)/4) ≤ b-6 ∧ 16 ≤ (b-6)/4 ∧
      47 ≤ 3*((b-6)/4) := by omega

/-- The genuine kernel lift after prescribing the spare row values.
The four slot equations are the radial relations in HIGHER §3. -/
theorem four_slot_kernel_lift
    {Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V]
    (F : Y →ₗ[ℂ] V) (y : Y) (v : Fin 4 → Y)
    (h : F y = ∑ i, F (v i)) :
    F (y - ∑ i, v i) = 0 := by
  rw [map_sub,map_sum,h,sub_self]

end RectangularH3.ElevenCore
