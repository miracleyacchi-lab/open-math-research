import TuneHardG59
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace RectangularH3.G59
noncomputable section
variable {ι W : Type*} [DecidableEq ι] [AddCommGroup W] [Module ℂ W]

/-- The common direction's donor coefficient is witnessed by an explicit
normalized functional, which kills every unreserved donor label. This
functional agrees with the genuine reserved coordinate on the donor
span when the incident list is independent. -/
theorem common_direction_functional (y : ι → W) (s t : Finset ι) (j : ι)
    (htop : Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι)) ⊔
      Submodule.span ℂ (y '' (t : Set ι)) = ⊤)
    (hj : j ∈ s)
    (hnew : y j ∉ Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι))) :
    ∃ w ∈ Submodule.span ℂ (y '' (s : Set ι)),
      w ∈ Submodule.span ℂ (y '' (t : Set ι)) ∧
      ∃ H : W →ₗ[ℂ] ℂ, H w = 1 ∧ H (y j) = 1 ∧
        ∀ z ∈ Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι)), H z = 0 := by
  classical
  obtain ⟨w,hwD,hwR,hw⟩ := common_reserved y s t j htop hj
  obtain ⟨f,hf,hf₀⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnew inferInstance
  let H := (f (y j))⁻¹ • f
  have vanish (z : W) (hz : z ∈ Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι))) :
      f z = 0 := by
    have hm := Submodule.mem_map_of_mem hz (f := f)
    rwa [hf₀,Submodule.mem_bot] at hm
  have he : f w = f (y j) := sub_eq_zero.mp (by rw [← map_sub]; exact vanish _ hw)
  have hH : H (y j) = 1 := inv_mul_cancel₀ hf
  refine ⟨w,hwD,hwR,H,?_,hH,?_⟩
  · change (f (y j))⁻¹ * f w = 1
    rwa [he]
  · intro z hz
    change (f (y j))⁻¹ * f z = 0
    rw [vanish z hz,mul_zero]

#print axioms common_direction_functional
end
end RectangularH3.G59
