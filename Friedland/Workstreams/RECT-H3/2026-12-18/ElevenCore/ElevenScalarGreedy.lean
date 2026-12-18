import ElevenScalarLocalBasis
import ElevenLiftSlots

namespace RectangularH3.ElevenCore

/-- SECOND §3.1: each spare's product family spans its restricted
kernel. As long as the common kernel is not contained in the current
span, any spare with unused capacity supplies a new product. -/
theorem scalar_greedy_step
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (K0 : Submodule ℂ W) (K : Fin 3 → Submodule ℂ W)
    (P : Fin 3 → Set W)
    (hP : ∀ r, Submodule.span ℂ (P r) = K r)
    (h0 : ∀ r, K0 ≤ K r)
    (M : Submodule ℂ W) (hm : ¬ K0 ≤ M)
    (T : ℕ) (n : Fin 3 → ℕ)
    (hn : ∑ r, n r < 3*T) :
    ∃ r : Fin 3, n r < T ∧ ∃ v ∈ P r, v ∉ M := by
  classical
  have hr : ∃ r : Fin 3, n r < T := by
    by_contra h
    push_neg at h
    have hh : (∑ r : Fin 3, T) ≤ ∑ r, n r :=
      Finset.sum_le_sum (fun r _ => h r)
    simp at hh
    omega
  obtain ⟨r,hr⟩ := hr
  refine ⟨r,hr,?_⟩
  by_contra h
  push_neg at h
  apply hm
  apply (h0 r).trans
  rw [← hP r]
  exact Submodule.span_le.mpr h

/-- The exact capacity margin after the initial six projections per
spare and before the last of the 29 common-kernel increments. -/
theorem scalar_greedy_capacity (b q : ℕ) (hb : 70 ≤ b) (hq : q < 29)
    (n : Fin 3 → ℕ) (hn : ∑ r, n r = 18+q) :
    ∑ r, n r < 3*((b-6)/4) := by
  rw [hn]
  have h := (fourSlots_capacity b hb).2.2
  omega

end RectangularH3.ElevenCore
