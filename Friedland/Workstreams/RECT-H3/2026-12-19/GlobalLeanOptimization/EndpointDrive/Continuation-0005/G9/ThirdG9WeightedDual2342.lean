import ThirdG9WeightedGrid2342
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix Module MvPolynomial
open scoped BigOperators

/-- This is the exact annihilator test for the physical same-configuration
special fibre. It includes all original arms at base, and evaluates the
physical x_i/y_j cross on its one extra vector (including a shared pair
of targets if that is the actual extra vector). -/
theorem g9_weighted_dual_hzero2342 {a b c r : ℕ} {S : Type*} [Fintype S]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (base extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 base order) :
    Function.Surjective (g9PhysicalZeroMatrix2342 x y base extra order picks).mulVec ↔
      ∀ w : TensorIndex a b c → ℂ,
        (tangentMatrix x y base)ᵀ.mulVec w = 0 →
        (∀ s : S, ∑ u : TensorIndex a b c,
          (g9WeightedFactor2342 x y (picks s) u.1 u.2.1 *
            extra (picks s).earlier u.2.2) * w u = 0) → w = 0 := by
  classical
  let T := g9PhysicalZeroMatrix2342 x y base extra order picks
  have hEq (w : TensorIndex a b c → ℂ) : Tᵀ.mulVec w = 0 ↔
      (tangentMatrix x y base)ᵀ.mulVec w = 0 ∧
        (∀ s : S, ∑ u : TensorIndex a b c,
          (g9WeightedFactor2342 x y (picks s) u.1 u.2.1 *
            extra (picks s).earlier u.2.2) * w u = 0) := by
    constructor
    · intro h
      refine ⟨funext fun q => congrFun h (Sum.inl q),fun s => congrFun h (Sum.inr s)⟩
    · rintro ⟨h1,h2⟩
      funext q
      cases q with
      | inl q => exact congrFun h1 q
      | inr q => exact h2 q
  have hLin : T.rank = Module.finrank ℂ ↥(LinearMap.range T.mulVecLin) := rfl
  have hDual : Tᵀ.rank = Module.finrank ℂ ↥(LinearMap.range Tᵀ.mulVecLin) := rfl
  have hFin : Module.finrank ℂ (TensorIndex a b c → ℂ) = Fintype.card (TensorIndex a b c) := by
    simp
  constructor
  · intro h w hOrd hCross
    have hw := (hEq w).mpr ⟨hOrd,hCross⟩
    have hT : LinearMap.range T.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr h
    have hR : T.rank = Fintype.card (TensorIndex a b c) := by
      rw [hLin,hT,finrank_top,hFin]
    have hf := LinearMap.finrank_range_add_finrank_ker Tᵀ.mulVecLin
    have hh : Module.finrank ℂ ↥(LinearMap.ker Tᵀ.mulVecLin) = 0 := by
      rw [← hDual,Matrix.rank_transpose,hR,hFin] at hf
      omega
    have hk : LinearMap.ker Tᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hh
    rw [← Submodule.mem_bot ℂ]
    rw [← hk]
    exact LinearMap.mem_ker.mpr hw
  · intro h
    have hinj : Function.Injective Tᵀ.mulVecLin := by
      apply LinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro w hw
      obtain ⟨h1,h2⟩ := (hEq w).mp (LinearMap.mem_ker.mp hw)
      exact h w h1 h2
    have hR : T.rank = Fintype.card (TensorIndex a b c) := by
      rw [← Matrix.rank_transpose T,hDual,LinearMap.finrank_range_of_inj hinj,hFin]
    have hT : LinearMap.range T.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rwa [← hLin,hFin])
    exact LinearMap.range_eq_top.mp hT

#print axioms g9_weighted_dual_hzero2342
end
end RectangularH3.ThirdG9
