import DuetU2.Eta72

/-!
# 連立系 (72)：基底の取り替え（第8.41節の固有基底）

係数を可逆行列 `M` で取り替えた系（`A' = M A`, `Out' = M Out`）の解空間は、
各区間ごとに `Z ↦ Z M` で元の系の解空間と同型（`ann(rows·E) = E⁻¹·ann(rows)`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable {ι : Type*} [Fintype ι] {S v : ℕ}

/-- 係数行の取り替え `(M • r) a = Σ_b M a b * r b`。 -/
def mulRows (M : Matrix ι ι ℂ) (F : ℕ → Fin v → ι → ℂ) : ℕ → Fin v → ι → ℂ :=
  fun i c a => ∑ b', M a b' * F i c b'

theorem sum_mulRows (M : Matrix ι ι ℂ) (F : ℕ → Fin v → ι → ℂ) (z : ι → ℂ) (i : ℕ) (c : Fin v) :
    ∑ a, z a * mulRows M F i c a = ∑ b', (z ᵥ* M) b' * F i c b' := by
  simp only [mulRows, vecMul, dotProduct, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/-- 区間ごとの右からの掛け算。 -/
noncomputable def blkMul (M : Matrix ι ι ℂ) :
    (Fin (S + 1) × ι → ℂ) →ₗ[ℂ] (Fin (S + 1) × ι → ℂ) where
  toFun Z x := ((fun a => Z (x.1, a)) ᵥ* M) x.2
  map_add' Z W := by
    funext x
    show (((fun a => Z (x.1, a)) + (fun a => W (x.1, a))) ᵥ* M) x.2 = _
    rw [add_vecMul]; rfl
  map_smul' r Z := by
    funext x
    show ((r • fun a => Z (x.1, a)) ᵥ* M) x.2 = _
    rw [smul_vecMul]; rfl

theorem blkMul_apply (M : Matrix ι ι ℂ) (Z : Fin (S + 1) × ι → ℂ) (j : Fin (S + 1)) (a : ι) :
    blkMul (S := S) M Z (j, a) = ((fun a => Z (j, a)) ᵥ* M) a := rfl

theorem blkMul_mul (M N : Matrix ι ι ℂ) (Z : Fin (S + 1) × ι → ℂ) :
    blkMul (S := S) N (blkMul M Z) = blkMul (M * N) Z := by
  funext x; simp only [blkMul, LinearMap.coe_mk, AddHom.coe_mk, vecMul_vecMul]

theorem blkMul_one [DecidableEq ι] (Z : Fin (S + 1) × ι → ℂ) : blkMul (S := S) (1 : Matrix ι ι ℂ) Z = Z := by
  funext x; simp [blkMul]

theorem mem_sol72_mulRows (M : Matrix ι ι ℂ) (A Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ)
    (Z : Fin (S + 1) × ι → ℂ) :
    Z ∈ Sol72 S (mulRows M A) (mulRows M Out) b ↔ blkMul M Z ∈ Sol72 S A Out b := by
  rw [mem_sol72_iff, mem_sol72_iff]
  simp only [sum_mulRows, blkMul_apply]

/-- **基底の取り替えで次元は不変。** -/
theorem finrank_sol72_mulRows [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : IsUnit M.det)
    (A Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) :
    finrank ℂ (Sol72 S (mulRows M A) (mulRows M Out) b) = finrank ℂ (Sol72 S A Out b) := by
  have hinv : M * M⁻¹ = 1 := mul_nonsing_inv M hM
  have hinv' : M⁻¹ * M = 1 := nonsing_inv_mul M hM
  let Φ : (Fin (S + 1) × ι → ℂ) ≃ₗ[ℂ] (Fin (S + 1) × ι → ℂ) :=
    { blkMul M with
      invFun := blkMul M⁻¹
      left_inv := fun Z => by
        show blkMul M⁻¹ (blkMul M Z) = Z
        rw [blkMul_mul, hinv, blkMul_one]
      right_inv := fun Z => by
        show blkMul M (blkMul M⁻¹ Z) = Z
        rw [blkMul_mul, hinv', blkMul_one] }
  have hmap : (Sol72 S (mulRows M A) (mulRows M Out) b).map Φ.toLinearMap = Sol72 S A Out b := by
    ext W
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact (mem_sol72_mulRows M A Out b Z).mp hZ
    · intro hW
      refine ⟨Φ.symm W, ?_, by simp⟩
      show Φ.symm W ∈ Sol72 S (mulRows M A) (mulRows M Out) b
      rw [mem_sol72_mulRows]
      have : blkMul M (Φ.symm W) = W := Φ.apply_symm_apply W
      rw [this]; exact hW
  rw [← hmap, LinearEquiv.finrank_map_eq]

end RectangularH3.DuetU2
