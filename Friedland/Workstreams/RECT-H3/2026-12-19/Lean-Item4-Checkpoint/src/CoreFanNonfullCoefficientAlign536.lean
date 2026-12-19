import CoreFanActualNonfull340
import CoreFanFlagSymmetry460

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial

/-- The actual empty-prefix coefficient flag is the original conormal
column range in the nonfull rank stratum. -/
theorem nonfull_coefficient_align536 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (h : extendedContact308 inc f x =
      ker (slices293 (fun i => eval x (f i))).transpose.mulVecLin) :
    actualCoefficient460 inc f x ∅ = range (slices293 (fun i => eval x (f i))).mulVecLin := by
  let G := slices293 (fun i => eval x (f i))
  let d := dotProductEquiv ℂ (Fin a × Fin b)
  have H := fan_actual_support_eq_flag340 inc f x h
  change range (d.toLinearMap.comp G.mulVecLin) = (extendedContact308 inc f x).dualAnnihilator at H
  rw [LinearMap.range_comp] at H
  ext z
  simp only [actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  constructor
  · rintro ⟨hz,_⟩
    have hd : d z ∈ (range G.mulVecLin).map d.toLinearMap := H.symm ▸ hz
    obtain ⟨p,hp,he⟩ := hd
    exact (d.injective he) ▸ hp
  · intro hz
    refine ⟨?_,fun i => (Finset.notMem_empty _ i.property).elim⟩
    exact H ▸ Submodule.mem_map_of_mem hz

#print axioms nonfull_coefficient_align536
end RectangularH3.FortyEight.SmallWide
