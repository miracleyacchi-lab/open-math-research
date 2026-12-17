import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The genuine main five-coordinate conic witness for stationary Fourier. -/
namespace RectangularH3.FortyEight.Fourier.Main
noncomputable section

def conicB (t : ℂ) : Fin 5 → ℂ := ![1, t, t ^ 2, 0, 0]
def conicA (t : ℂ) : Fin 5 → ℂ := ![1, 0, 0, t - 1, t ^ 2 - 1]
def conicInfinity : Fin 5 → ℂ := ![0, 0, 0, 0, 1]

def scale (lam η : ℂ) : ℂ := -lam / (1 - η)

private def raw (lam η u : ℂ) (x : Fin 5 → ℂ) : ℂ × ℂ :=
  (-lam * x 0 + (1 + u * lam) * x 1 - u * x 2 + scale lam η * x 3,
   -lam * x 0 + x 1 - scale lam η * η * x 3 + scale lam η * x 4)

/-- The actual map out of the common five-dimensional conic space. -/
def columnMap (lam η u : ℂ) : (Fin 5 → ℂ) →ₗ[ℂ] ℂ × ℂ where
  toFun := raw lam η u
  map_add' := by
    intro x y
    ext <;> simp only [raw, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' := by
    intro d x
    ext <;> simp only [raw, Pi.smul_apply, Prod.smul_mk,
      smul_eq_mul, RingHom.id_apply] <;> ring

theorem shared_mark : conicB 0 = conicA 1 := by
  ext i
  fin_cases i <;> norm_num [conicB, conicA]

theorem scale_identity (lam η : ℂ) (hη : η ≠ 1) :
    scale lam η * (1 - η) = -lam := by
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hη.symm)

theorem scale_ne_zero {lam η : ℂ} (hlam : lam ≠ 0) (hη : η ≠ 1) :
    scale lam η ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr hlam) (sub_ne_zero.mpr hη.symm)

theorem map_conicB (lam η u t : ℂ) :
    columnMap lam η u (conicB t) = ((t - lam) * (1 - u * t), t - lam) := by
  ext <;> simp [columnMap, raw, conicB] <;> ring

theorem map_conicA (lam η u t : ℂ) (hη : η ≠ 1) :
    columnMap lam η u (conicA t) =
      (scale lam η * (t - η), scale lam η * (t - η) * t) := by
  have h := scale_identity lam η hη
  ext <;> simp [columnMap, raw, conicA] <;>
    linear_combination -h

theorem map_infinity (lam η u : ℂ) :
    columnMap lam η u conicInfinity = (0, scale lam η) := by
  ext <;> simp [columnMap, raw, conicInfinity]

theorem owners_in_kernel (lam η u : ℂ) (hη : η ≠ 1) :
    conicB lam ∈ LinearMap.ker (columnMap lam η u) ∧
    conicA η ∈ LinearMap.ker (columnMap lam η u) := by
  simp [LinearMap.mem_ker, map_conicB, map_conicA, hη]

/-- Exact right section as vectors; linearity of the section is not needed. -/
theorem columnMap_surjective {lam η u : ℂ} (hlam : lam ≠ 0) (hu : u ≠ 0) :
    Function.Surjective (columnMap lam η u) := by
  intro y
  refine ⟨![-y.2 / lam, 0, (y.2 - y.1) / u, 0, 0], ?_⟩
  ext <;> simp [columnMap, raw] <;> (field_simp; all_goals ring)

theorem owners_coefficients_zero {lam η d₁ d₂ : ℂ}
    (hlam : lam ≠ 0) (hη : η ≠ 1)
    (h : d₁ • conicB lam + d₂ • conicA η = 0) : d₁ = 0 ∧ d₂ = 0 := by
  have hb := congrFun h (1 : Fin 5)
  have ha := congrFun h (3 : Fin 5)
  simp [conicA, conicB, smul_eq_mul] at hb ha
  exact ⟨hb.resolve_right hlam,
    ha.resolve_right (sub_ne_zero.mpr hη)⟩

#print axioms shared_mark
#print axioms map_conicB
#print axioms map_conicA
#print axioms map_infinity
#print axioms owners_in_kernel
#print axioms columnMap_surjective
#print axioms owners_coefficients_zero

end
end RectangularH3.FortyEight.Fourier.Main
