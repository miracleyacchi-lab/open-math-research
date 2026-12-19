import CoreFanTerminalFirstBudget467
import CoreFanFlagSymmetry460
import CoreFanMixedPairRows376
import CoreFanActualFlagWidth320

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

/-- When the terminal budget is reached, the intersection of the
actual outer flag and the selected marked pair kernels is zero.
This uses the old radials of the same configuration and the entire
first slice at each selected label, not a sampled coefficient plane. -/
theorem actual_terminal_flag468 {a b c r k : ℕ} {σ : Type*}
    (inc : Arm293 a b c r ↪ σ)
    (word : Fiber293 a b c → MvPolynomial σ ℂ) (t : Fin k ↪ Fin r)
    (hb : 1≤b) (hk : k≤a) (hCount : a*b≤r+k*(b-1)) :
    Generic (fun x : σ → ℂ =>
      actualCoefficient460 inc word x (Finset.univ.map t)=⊥) := by
  apply (terminal_first_actual467 inc t hb hk hCount).mono
  intro x hx
  apply eq_bot_iff.mpr
  intro z hz
  rw [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf] at hz
  obtain ⟨hzR,hzP⟩ := hz
  have hzS : dotProductEquiv ℂ (Fin a × Fin b) z∈
      (extendedContact308 inc word x).dualAnnihilator := hzR
  change z = 0
  apply hx z
  · intro i
    exact ((Submodule.mem_dualAnnihilator _).mp hzS) _
      (fan_actual_contact_contains_radial320 inc word x (Submodule.subset_span ⟨i,rfl⟩))
  · intro j l
    let w : ↥(Finset.univ.map t) := ⟨t j,Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
    have hh := congrFun (LinearMap.mem_ker.mp (hzP w)) (.inr l)
    change (fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) (t j) *ᵥ z) (.inr l)=0 at hh
    rwa [mixed_pair_right376] at hh

#print axioms actual_terminal_flag468
end
end RectangularH3.FortyEight.SmallWide
