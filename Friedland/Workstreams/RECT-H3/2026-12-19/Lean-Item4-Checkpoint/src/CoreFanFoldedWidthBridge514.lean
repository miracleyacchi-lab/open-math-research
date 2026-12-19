import CoreFanFoldedActualLocal513

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

/-- Saturation of the actual first-test kernels makes the projection
images of the conormal support and outer coefficient plane identical. -/
theorem folded_projection_image_eq514 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ inc)) *ᵥ (fun i => eval x (f i)) = 0)
    (i : Fin r)
    (hSat : (ker (literalBorderFirst365 (literalMarkOf294 (x ∘ inc))
      (slices293 (fun p => eval x (f p))) i)).map
      (literalPairMatrix362 (literalMarkOf294 (x ∘ inc)) i).mulVecLin ≤
      extendedContact308 inc f x) :
    let m := literalMarkOf294 (x ∘ inc)
    let T := slices293 (fun p => eval x (f p))
    let A := (fixedPairMatrix364 m i).mulVecLin
    (actualCoefficient460 inc f x ∅).map A = (range T.mulVecLin).map A := by
  dsimp only
  let m := literalMarkOf294 (x ∘ inc)
  let T := slices293 (fun p => eval x (f p))
  let X := literalPairMatrix362 m i
  let A := (fixedPairMatrix364 m i).mulVecLin
  let D := T.transpose.mulVecLin.comp X.mulVecLin
  let Z := actualCoefficient460 inc f x ∅
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    have hza := (Submodule.mem_inf.mp hz).1
    let φ := dotProductEquiv ℂ (PairArm300 a b) (A z)
    have hp : φ ∈ (ker D).dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro η hη
      have hη' : η ∈ ker (literalBorderFirst365 m T i) := by
        apply mem_ker.mpr
        change dotProductEquiv ℂ (Fin c) (D η) = 0
        rw [mem_ker.mp hη,map_zero]
      have hS := hSat (Submodule.mem_map_of_mem hη')
      have hAnn := (Submodule.mem_dualAnnihilator _).mp hza _ hS
      change (X.transpose *ᵥ z) ⬝ᵥ η = 0
      rw [dotProduct_comm,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
      change z ⬝ᵥ (X *ᵥ η) = 0 at hAnn
      exact (dotProduct_comm _ _).trans hAnn
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hp
    obtain ⟨ψ,hψ⟩ := hp
    let u := (dotProductEquiv ℂ (Fin c)).symm ψ
    have hψ1 : dotProductEquiv ℂ (Fin c) u=ψ := LinearEquiv.apply_symm_apply _ _
    refine ⟨T *ᵥ u,⟨u,rfl⟩,?_⟩
    apply (dotProductEquiv ℂ (PairArm300 a b)).injective
    change _ = φ
    rw [← hψ]
    apply LinearMap.ext
    intro η
    have h := LinearMap.congr_fun hψ1 (D η)
    change u ⬝ᵥ (T.transpose *ᵥ (X *ᵥ η)) = ψ (D η) at h
    change ((X.transpose *ᵥ (T *ᵥ u)) ⬝ᵥ η) = ψ (D η)
    rw [dotProduct_comm,Matrix.dotProduct_transpose_mulVec,dotProduct_comm,
      ← Matrix.dotProduct_transpose_mulVec]
    exact h
  · exact Submodule.map_mono (folded_actual_mark_local513 inc f x hf).1

#print axioms folded_projection_image_eq514
end
end RectangularH3.FortyEight.SmallWide
