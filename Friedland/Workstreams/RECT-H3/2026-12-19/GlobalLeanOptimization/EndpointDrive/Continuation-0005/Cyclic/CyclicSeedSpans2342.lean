import CyclicOrdinarySeed2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped BigOperators

theorem matrix_column_mem0005 {I J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix I J ℂ) (j : J) : (fun q => B q j) ∈ LinearMap.range B.mulVecLin :=
  ⟨Pi.single j 1, Matrix.mulVec_single_one _ _⟩

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (V : Fin 25 → G → Fin 25 → ℂ)

noncomputable def cyclicSeedRange2342 (t : RawYZ2320 → ℂ) :
    Submodule ℂ (TensorIndex 25 47 75 → ℂ) :=
  LinearMap.range ((cyclicCommonMatrix2342 A center speed V).map (eval (physicalSeed2342 t))).mulVecLin

theorem cyclic_seed_y2342 (t : RawYZ2320 → ℂ) (i : Fin 25) (j : Fin (M i.val))
    (v : Fin 75 → ℂ) :
    pureCyclic2258 (rowDirection2320 i) (fun l => t (rawYIndex2320 (nativeLabel i j) l)) v ∈
      cyclicSeedRange2342 A center speed V t := by
  apply cyclic_base_range_le2342 A center speed V (physicalSeed2342 t)
  rw [cyclic_base_read2342, ← cyclic_x_seed2342 A center speed V t i j]
  exact ordinary_third_arm_any2342 _ _ _ (nativeLabel i j) v

theorem cyclic_seed_own2342 (t : RawYZ2320 → ℂ) (i : Fin 25) (u : Fin 47 → ℂ)
    (j : Fin (M i.val)) :
    pureCyclic2258 (rowDirection2320 i) u (fun l => t (rawZIndex2320 (nativeLabel i j) l)) ∈
      cyclicSeedRange2342 A center speed V t := by
  apply cyclic_base_range_le2342 A center speed V (physicalSeed2342 t)
  rw [cyclic_base_read2342, ← cyclic_x_seed2342 A center speed V t i j]
  exact ordinary_second_arm_any2342 _ _ _ (nativeLabel i j) u

theorem cyclic_seed_prev_next2342 (t : RawYZ2320 → ℂ) (hc : ∀ i, Function.Injective (center i))
    (i : Fin 25) (j u : Fin (M i.val)) :
    pureCyclic2258 (rowDirection2320 (ownerNext2320 i)) (fun l => t (rawYIndex2320 (nativeLabel i j) l))
      (fun l => t (rawZIndex2320 (nativeLabel i u) l)) ∈ cyclicSeedRange2342 A center speed V t := by
  let D := eval (physicalSeed2342 t) (etaProduct2258 (A i) (center i) (speed i) eta2342 u)
  have hD : D ≠ 0 := eta_product_at_zero_ne2258 (A i) (center i) (speed i) eta2342 (physicalSeed2342 t)
    u rfl (hc i)
  have hcol : (fun q => eval (physicalSeed2342 t) (cyclicHeadMatrix2342 A center speed V i u j q))
      ∈ cyclicSeedRange2342 A center speed V t := by
    classical
    let B := (cyclicCommonMatrix2342 A center speed V).map (eval (physicalSeed2342 t))
    let p : CyclicColumn2342 := .inr (.inl ⟨i,u,j⟩)
    exact matrix_column_mem0005 B p
  have he := predecessor_head_at_theta_zero2320 (nativeLabel i) (rowDirection2320 (ownerNext2320 i))
    (A i) (center i) (speed i) (V i) eta2342 theta2342 yi2342 zi2342 (physicalSeed2342 t) rfl u j
  change (fun q => eval (physicalSeed2342 t) (cyclicHeadMatrix2342 A center speed V i u j q)) =
    D • pureCyclic2258 (rowDirection2320 (ownerNext2320 i))
      (fun l => t (rawYIndex2320 (nativeLabel i j) l)) (fun l => t (rawZIndex2320 (nativeLabel i u) l)) at he
  rw [he] at hcol
  have hh := (cyclicSeedRange2342 A center speed V t).smul_mem D⁻¹ hcol
  rwa [smul_smul, inv_mul_cancel₀ hD, one_smul] at hh

#print axioms cyclic_seed_y2342
#print axioms cyclic_seed_own2342
#print axioms cyclic_seed_prev_next2342
end RectangularH3.G29OneTarget
