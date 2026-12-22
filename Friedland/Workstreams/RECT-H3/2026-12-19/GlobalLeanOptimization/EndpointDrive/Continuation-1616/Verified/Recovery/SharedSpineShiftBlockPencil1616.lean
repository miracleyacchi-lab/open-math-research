import SharedSpineFullMultibatchLiteral
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
namespace RectangularH3.SharedSpine
open Matrix Function Module

theorem shiftBlock_pencil_annihilator
    {K : Type} [Field K] {n : ℕ} (lam : K)
    (φ : (Fin (n+2) → K) →ₗ[K] K) :
    (∀ y, φ ((blockFp n) y - lam • (blockF0 n) y) = 0) ↔
      ∃ c : K, ∀ j : Fin (n+2), φ (Pi.single j 1) = c * lam ^ j.val := by
  classical
  constructor
  · intro h
    refine ⟨φ (Pi.single 0 1),?_⟩
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i hi =>
      have hz := h (Pi.single i 1)
      simp only [blockF0,blockFp,Fintype.linearCombination_apply_single,one_smul,map_sub,map_smul,
        smul_eq_mul,sub_eq_zero] at hz
      rw [hz,hi,Fin.val_succ,Fin.val_castSucc,pow_succ]
      ring
  · rintro ⟨c,hc⟩
    let L := φ.comp (blockFp n - lam • blockF0 n)
    have hL : L = 0 := by
      apply LinearMap.pi_ext
      intro j r
      change φ ((blockFp n) (Pi.single j r) - lam • (blockF0 n) (Pi.single j r)) = 0
      simp only [blockF0,blockFp,Fintype.linearCombination_apply_single,map_sub,map_smul,
        smul_eq_mul,hc,Fin.val_succ,Fin.val_castSucc,pow_succ]
      ring
    intro y
    exact congrFun (congrArg (fun f : (Fin (n+1) → K) →ₗ[K] K => ⇑f) hL) y

#print axioms shiftBlock_pencil_annihilator
end RectangularH3.SharedSpine
