import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
namespace SixOneLiteralSubbank
private theorem mulVec_eq_sum_left {F X I : Type*} [Field F] [Fintype I]
    (M : Matrix X I F) (x : I → F) : M.mulVec x = ∑ i, x i • M.col i := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem use_projected_physical_subbank {F T K U I : Type*} [Field F]
    [Fintype U] [Fintype I]
    (Q : (T → F) →ₗ[F] (K → F)) (own : Matrix T U F) (physical : Matrix T I F)
    (projected : Matrix K I F)
    (hcol : ∀ i, Q (physical.col i) = projected.col i)
    (x : I → F) :
    Q ((Matrix.fromCols own physical).mulVec (Sum.elim 0 x)) = projected.mulVec x := by
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add,
    mulVec_eq_sum_left physical x, map_sum, mulVec_eq_sum_left projected x]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hcol]

theorem extend_kernel_in_physical_subbank {F T U I : Type*} [Field F]
    [Fintype U] [Fintype I] (own : Matrix T U F) (physical : Matrix T I F)
    (x : U → F) :
    (Matrix.fromCols own physical).mulVec (Sum.elim x 0) = own.mulVec x := by
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]
end SixOneLiteralSubbank

namespace SixOneOwnThirdLift
open Function Matrix
open scoped BigOperators Matrix
variable {B C K : Type*} [Fintype B] [DecidableEq B]

noncomputable def columns (P : (B → ℂ) →ₗ[ℂ] (K → ℂ)) (z : C → ℂ) :
    Matrix (K × C) B ℂ := fun r b => (P (Pi.single b 1)) r.1 * z r.2

theorem ownThird_from_B (P : (B → ℂ) →ₗ[ℂ] (K → ℂ))
    (hp : Surjective P) (z : C → ℂ) (Y : K → ℂ) :
    ∃ x, (columns P z).mulVec x = (fun p : K×C => Y p.1 * z p.2) := by
  obtain ⟨x,rfl⟩ := hp Y
  refine ⟨x,?_⟩
  have hx : (∑ b, x b • (Pi.single b 1 : B→ℂ)) = x := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have he : (∑ b, x b • P (Pi.single b 1)) = P x := by
    simp only [← map_smul, ← map_sum, hx]
  funext p
  rw [← he]
  simp only [mulVec, dotProduct, columns, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  ring
end SixOneOwnThirdLift
#print axioms SixOneLiteralSubbank.use_projected_physical_subbank
#print axioms SixOneOwnThirdLift.ownThird_from_B
