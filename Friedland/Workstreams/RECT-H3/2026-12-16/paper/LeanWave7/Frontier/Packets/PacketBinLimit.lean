import PacketLimit
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# One parameter for every block and every evaluation

Different powers may separate the coefficient blocks only if each test
annihilates all lower powers. A fixed left inverse detects simultaneous
rank for the resulting family of rescaled rows.
-/
namespace RectangularH3.Packet.Bin
open Matrix Filter Topology

noncomputable section

theorem weighted_limit {I : Type*} [Fintype I] (p : I → ℕ) (hp : Function.Injective p)
    (f : I → ℂ) (i : I) (hf : ∀ j, p j < p i → f j = 0) :
    Tendsto (fun η : ℂ => (η^p i)⁻¹ * ∑ j, η^p j * f j) (𝓝[≠] 0) (𝓝 (f i)) := by
  classical
  simp_rw [Finset.mul_sum]
  have h := tendsto_finsetSum (f := fun j (η : ℂ) => (η^p i)⁻¹ * (η^p j * f j))
    (a := fun j => if j=i then f i else 0) (x := 𝓝[≠] 0) Finset.univ
  have hh : ∀ j : I, Tendsto (fun η : ℂ => (η^p i)⁻¹ * (η^p j * f j))
      (𝓝[≠] 0) (𝓝 (if j=i then f i else 0)) := by
    intro j
    by_cases hji : j=i
    · subst j
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' (punctured_ne_zero.mono ?_)
      intro η hη
      exact (inv_mul_cancel_left₀ (pow_ne_zero _ hη) (f i)).symm
    rw [if_neg hji]
    rcases lt_or_gt_of_ne (hp.ne hji) with hlt|hgt
    · simp only [hf _ hlt,mul_zero]; exact tendsto_const_nhds
    have hx : Tendsto (fun η : ℂ => η^(p j-p i)*f j) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow (Nat.sub_pos_of_lt hgt).ne',zero_mul] using
        (punctured_tendsto.pow (p j-p i)).mul
          (tendsto_const_nhds (x := f j) (f := 𝓝[≠] (0 : ℂ)))
    refine hx.congr' (punctured_ne_zero.mono ?_)
    intro η hη
    have he : η^p j = η^p i * η^(p j-p i) := by rw [← pow_add,Nat.add_sub_of_le hgt.le]
    simp only [he,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ hη)]
  simpa using h (fun j _ => hh j)

theorem limit_inj {I J : Type*} [Fintype I] [Fintype J]
    (A : ℂ → Matrix I J ℂ) (B : Matrix I J ℂ)
    (hl : ∀ i j, Tendsto (fun η => A η i j) (𝓝[≠] 0) (𝓝 (B i j)))
    (hb : Function.Injective B.mulVec) :
    ∀ᶠ η in 𝓝[≠] (0 : ℂ), Function.Injective (A η).mulVec := by
  classical
  obtain ⟨g,hg⟩ := B.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hb)
  let C := LinearMap.toMatrix' g
  have hu : IsUnit (C * B) := Matrix.mulVec_surjective_iff_isUnit.mp (by
    intro y
    refine ⟨y,?_⟩
    rw [← Matrix.mulVec_mulVec,show C = _ from rfl,LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hg y)
  have h (i j : J) : Tendsto (fun η => (C * A η) i j) (𝓝[≠] 0) (𝓝 ((C * B) i j)) := by
    simp_rw [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hl k j)
  have hd : Tendsto (fun η => (C * A η).det) (𝓝[≠] 0) (𝓝 (C * B).det) := by
    simp_rw [Matrix.det_apply']
    refine tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul ?_
    exact tendsto_finsetProd _ fun j _ => h (σ j) j
  refine (hd.eventually_ne ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero).mono ?_
  intro η hη x y hxy
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hη))
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hxy]

end
#print axioms weighted_limit
#print axioms limit_inj
end RectangularH3.Packet.Bin
