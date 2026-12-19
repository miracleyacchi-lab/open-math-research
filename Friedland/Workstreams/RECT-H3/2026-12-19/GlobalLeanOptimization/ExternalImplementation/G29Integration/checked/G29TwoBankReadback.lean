import G29Block01RankTransport
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.External.G29
open scoped BigOperators Matrix

variable {K Q J I₀ I₁ : Type*} [Field K] [Fintype Q] [Fintype J]

/-- A row of the transpose restricted to one output bank. -/
def transposeRestricted01 (A : Matrix (Fin 2 × Q) J K) (k : Fin 2) (j : J) :
    (Q → K) →ₗ[K] K where
  toFun v := ∑ q, A (k,q) j * v q
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem two_bank_actual_transpose_surj
    (A : Matrix (Fin 2 × Q) J K) (i₀ : I₀ → J) (i₁ : I₁ → J)
    (f g : J) (q₀ q₁ : Q → K)
    (hother₀ : ∀ i q, A (1,q) (i₀ i) = 0)
    (hother₁ : ∀ i q, A (0,q) (i₁ i) = 0)
    (h₀ : ∀ u, (∀ i, transposeRestricted01 A 0 (i₀ i) u = 0) → ∃ t : K, u = t • q₀)
    (h₁ : ∀ u, (∀ i, transposeRestricted01 A 1 (i₁ i) u = 0) → ∃ t : K, u = t • q₁)
    (hdet : transposeRestricted01 A 0 f q₀ * transposeRestricted01 A 1 g q₁ -
      transposeRestricted01 A 1 f q₁ * transposeRestricted01 A 0 g q₀ ≠ 0) :
    Function.Surjective A.mulVec := by
  classical
  let B₀ : (Q → K) →ₗ[K] (I₀ → K) := LinearMap.pi (fun i => transposeRestricted01 A 0 (i₀ i))
  let B₁ : (Q → K) →ₗ[K] (I₁ → K) := LinearMap.pi (fun i => transposeRestricted01 A 1 (i₁ i))
  have hker₀ : ∀ v, B₀ v = 0 → ∃ t : K, v = t • q₀ := fun v h =>
    h₀ v (fun i => congrFun h i)
  have hker₁ : ∀ v, B₁ v = 0 → ∃ t : K, v = t • q₁ := fun v h =>
    h₁ v (fun i => congrFun h i)
  have hc := injective_of_two_corank_one_banks B₀ B₁
    (transposeRestricted01 A 0 f) (transposeRestricted01 A 0 g)
    (transposeRestricted01 A 1 f) (transposeRestricted01 A 1 g)
    q₀ q₁ hker₀ hker₁ hdet
  have hk (v : Fin 2 × Q → K) (hv : v ᵥ* A = 0) : v = 0 := by
    let v₀ : Q → K := fun q => v (0,q)
    let v₁ : Q → K := fun q => v (1,q)
    have he (j : J) : transposeRestricted01 A 0 j v₀ + transposeRestricted01 A 1 j v₁ = 0 := by
      have hh := congrFun hv j
      rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at hh
      simpa only [transposeRestricted01,LinearMap.coe_mk,AddHom.coe_mk, v₀, v₁, mul_comm, Pi.zero_apply] using hh
    have hb₀ : B₀ v₀ = 0 := by
      funext i
      have h := he (i₀ i)
      simpa [B₀,transposeRestricted01,hother₀] using h
    have hb₁ : B₁ v₁ = 0 := by
      funext i
      have h := he (i₁ i)
      simpa [B₁,transposeRestricted01,hother₁] using h
    have hz : (v₀,v₁) = (0,0) := hc (by simp [hb₀,hb₁, he])
    funext j
    rcases j with ⟨k,q⟩
    fin_cases k
    · exact congrFun (congrArg Prod.fst hz) q
    · exact congrFun (congrArg Prod.snd hz) q
  have inj : Function.Injective (fun w => Matrix.vecMul w A) := by
    intro u v h
    change u ᵥ* A = v ᵥ* A at h
    exact sub_eq_zero.mp (hk (u-v) (by rw [Matrix.sub_vecMul,h,sub_self]))
  have lin : LinearIndependent K A.row := Matrix.vecMul_injective_iff.mp inj
  change Function.Surjective A.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank,lin.rank_matrix,Module.finrank_pi]

#print axioms two_bank_actual_transpose_surj
end RectangularH3.External.G29
