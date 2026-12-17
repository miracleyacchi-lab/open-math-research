import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exact lifting of a common normalized polynomial minor. The caller
supplies actual row operations and the nonzero normalized special minor. -/
namespace RectangularH3.PaperOuter44.Receiver
open Polynomial
open scoped Polynomial BigOperators

theorem lift_normalized_minor {F I : Type} [Field F] [Infinite F]
    [Fintype I] [DecidableEq I]
    (M L N : Matrix I I F[X]) (order : I → ℕ)
    (hrows : L * M = Matrix.of (fun i j => (X : F[X]) ^ order i * N i j))
    (hzero : (N.map (evalRingHom 0)).det ≠ 0) (extra : Finset F) :
    ∃ t : F, t ≠ 0 ∧ t ∉ extra ∧ (M.map (evalRingHom t)).det ≠ 0 := by
  classical
  have hN : N.det ≠ 0 := by
    intro h
    apply hzero
    change ((evalRingHom (0 : F)).mapMatrix N).det = 0
    rw [← (evalRingHom (0 : F)).map_det, h, map_zero]
  have hp : (∏ i, (X : F[X]) ^ order i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ X_ne_zero)
  have hm : M.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hrows
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_mul_column] at h
    exact (mul_ne_zero hp hN) h.symm
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
    (insert 0 (extra ∪ M.det.roots.toFinset))
  refine ⟨t, fun ht0 => ht (Finset.mem_insert.mpr (.inl ht0)),
    fun he => ht (Finset.mem_insert.mpr (.inr (Finset.mem_union.mpr (.inl he)))), ?_⟩
  intro hz
  apply ht
  apply Finset.mem_insert.mpr
  apply Or.inr
  apply Finset.mem_union.mpr
  apply Or.inr
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hm).mpr
  change (evalRingHom t) M.det = 0
  rw [(evalRingHom t).map_det]
  exact hz

#print axioms lift_normalized_minor
end RectangularH3.PaperOuter44.Receiver
