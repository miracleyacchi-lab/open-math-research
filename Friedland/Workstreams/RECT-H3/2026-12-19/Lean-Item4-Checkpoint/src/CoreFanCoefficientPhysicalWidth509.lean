import CoreFanActualCoefficientExchange482
import CoreFanActualFlagWidth320

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

set_option maxHeartbeats 1000000 in
theorem actual_coefficient_physical_width509 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    let T := rawPairTangent313 (x ∘ e) i
    let Z := actualCoefficient460 e f x
    finrank ℂ (Z {i}) +
      finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) =
      finrank ℂ (Z ∅) := by
  classical
  dsimp only
  let u := x ∘ e
  let R := rawRadialSpan313 u
  let S := extendedContact308 e f x
  let T := rawPairTangent313 u i
  let Z := actualCoefficient460 e f x
  let D := dotProductEquiv ℂ (Fin a × Fin b)
  have h0 : Z ∅ = S.dualAnnihilator.comap D.toLinearMap := by
    ext v
    simp only [Z,actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf]
    exact ⟨And.left,fun hv => ⟨hv,fun j => (Finset.notMem_empty _ j.property).elim⟩⟩
  let M := (pairPoly300 i).map (eval u)
  have hT : T=range M.mulVecLin := rfl
  have hp : literalMarkPack294 (literalMarkOf294 u) = u := by
    funext ⟨j,k⟩
    rcases k with k | (k|k) <;> rfl
  have hK : ker (fixedPairMatrix364 (literalMarkOf294 u) i).mulVecLin =
      T.dualAnnihilator.comap D.toLinearMap := by
    rw [fixedPairMatrix364,hp,hT]
    ext v
    rw [LinearMap.mem_ker,Submodule.mem_comap,Submodule.mem_dualAnnihilator]
    change M.transpose *ᵥ v = 0 ↔ ∀ w ∈ range M.mulVecLin, D v w = 0
    constructor
    · intro hv _ hw
      obtain ⟨q,rfl⟩ := hw
      change v ⬝ᵥ (M *ᵥ q) = 0
      rw [← dotProduct_transpose_mulVec,hv,dotProduct_zero]
    · intro hv
      funext j
      let q : PairArm300 a b → ℂ := Pi.single j 1
      have hh := hv _ (LinearMap.mem_range_self M.mulVecLin q)
      change v ⬝ᵥ (M *ᵥ q) = 0 at hh
      rw [← dotProduct_transpose_mulVec,dotProduct_comm q] at hh
      simpa [q,dotProduct_single_one] using hh
  have h1 : Z {i} = (S.dualAnnihilator ⊓ T.dualAnnihilator).comap D.toLinearMap := by
    rw [show Z {i} = actualCoefficient460 e f x (insert i ∅) by simp [Z],
      actual_coefficient_insert482,← show Z ∅ = actualCoefficient460 e f x ∅ from rfl,h0,hK]
    rfl
  have hdim (X : Submodule ℂ (Module.Dual ℂ (Fin a × Fin b → ℂ))) :
      finrank ℂ (X.comap D.toLinearMap)=finrank ℂ X := by
    rw [← LinearEquiv.finrank_map_eq D (X.comap D.toLinearMap)]
    exact congrArg (fun U : Submodule ℂ (Module.Dual ℂ (Fin a × Fin b → ℂ)) => finrank ℂ U)
      (Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr D.surjective]; exact le_top))
  have hR : S.dualAnnihilator ≤ R.dualAnnihilator :=
    Submodule.dualAnnihilator_anti (fan_actual_contact_contains_radial320 e f x)
  have hRT : S.dualAnnihilator ⊓ (R ⊔ T).dualAnnihilator =
      S.dualAnnihilator ⊓ T.dualAnnihilator := by
    rw [Submodule.dualAnnihilator_sup_eq,← inf_assoc,inf_eq_left.mpr hR]
  have hW := fan_actual_flag_readout320 e f x i
  change finrank ℂ ↥(S.dualAnnihilator ⊓ (R ⊔ T).dualAnnihilator) + _ = finrank ℂ S.dualAnnihilator at hW
  rw [hRT] at hW
  change finrank ℂ (Z {i}) + _ = finrank ℂ (Z ∅)
  rw [h0,h1,hdim,hdim]
  exact hW

#print axioms actual_coefficient_physical_width509
end
end RectangularH3.FortyEight.SmallWide
