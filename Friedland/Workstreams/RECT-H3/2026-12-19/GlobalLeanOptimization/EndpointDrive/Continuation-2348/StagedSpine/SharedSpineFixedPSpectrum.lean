import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.SharedSpine
open Matrix Polynomial
variable {K V : Type*} [Field K] [CharZero K] [Fintype V] [DecidableEq V]

noncomputable def matrixSpectrumGuard {σ : Type*}
    (A : Matrix V V (MvPolynomial σ K)) : MvPolynomial σ K :=
  Polynomial.resultant A.charpoly A.charpoly.derivative (Fintype.card V) (Fintype.card V - 1)

theorem matrixSpectrumGuard_eval {σ : Type*} (x : σ → K)
    (A : Matrix V V (MvPolynomial σ K)) :
    MvPolynomial.eval x (matrixSpectrumGuard A) =
      Polynomial.resultant (A.map (MvPolynomial.eval x)).charpoly
        (A.map (MvPolynomial.eval x)).charpoly.derivative := by
  unfold matrixSpectrumGuard
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map,
    ← Matrix.charpoly_map]
  simp only [Polynomial.natDegree_derivative, Matrix.charpoly_natDegree_eq_dim]

theorem matrixSpectrumGuard_ne_zero_iff {σ : Type*} (x : σ → K)
    (A : Matrix V V (MvPolynomial σ K)) :
    MvPolynomial.eval x (matrixSpectrumGuard A) ≠ 0 ↔
      (A.map (MvPolynomial.eval x)).charpoly.Separable := by
  rw [matrixSpectrumGuard_eval, ne_eq, Polynomial.resultant_eq_zero_iff,
    Polynomial.Separable]
  let f := (A.map (MvPolynomial.eval x)).charpoly
  have hf : f ≠ 0 := (A.map (MvPolynomial.eval x)).charpoly_monic.ne_zero
  change (¬ ((f ≠ 0 ∨ f.derivative ≠ 0) ∧ ¬ IsCoprime f f.derivative)) ↔
    IsCoprime f f.derivative
  tauto

noncomputable def shiftSpectrumGuard (B : Matrix V V K) : MvPolynomial (V × V) K :=
  matrixSpectrumGuard (Matrix.of fun i j => MvPolynomial.X (i,j) - MvPolynomial.C (B i j))

theorem shiftSpectrumGuard_ne_zero_iff (B A : Matrix V V K) :
    MvPolynomial.eval (fun ij => A ij.1 ij.2) (shiftSpectrumGuard B) ≠ 0 ↔
      (A-B).charpoly.Separable := by
  rw [shiftSpectrumGuard, matrixSpectrumGuard_ne_zero_iff]
  have h : (Matrix.of fun i j => MvPolynomial.X (i,j) - MvPolynomial.C (B i j)).map
      (MvPolynomial.eval fun ij => A ij.1 ij.2) = A - B := by
    ext i j
    simp [Matrix.map_apply]
  rw [h]

theorem fixedP_simultaneous_simple_spectrum (B : Matrix V V K)
    (G : MvPolynomial (V × V) K) (hG : G ≠ 0) :
    ∃ A : Matrix V V K, MvPolynomial.eval (fun ij => A ij.1 ij.2) G ≠ 0 ∧
      (A-B).charpoly.Separable := by
  classical
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  let e := Fintype.equivFin V
  let d : V → K := fun i => ((e i).val : K)
  have hd : Function.Injective d := fun i j h => e.injective (Fin.ext (Nat.cast_injective h))
  have hs : (Matrix.diagonal d).charpoly.Separable := by
    rw [Matrix.charpoly_diagonal]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hd
  have hS : shiftSpectrumGuard B ≠ 0 := by
    intro h
    have he := (shiftSpectrumGuard_ne_zero_iff B (Matrix.diagonal d + B)).mpr
      (by simpa only [add_sub_cancel_right] using hs)
    exact he (by rw [h, map_zero])
  have hp : G * shiftSpectrumGuard B ≠ 0 := mul_ne_zero hG hS
  obtain ⟨u, hu⟩ : ∃ u, MvPolynomial.eval u (G * shiftSpectrumGuard B) ≠ 0 := by
    by_contra! hn
    apply hp
    apply MvPolynomial.funext
    simpa only [map_zero] using hn
  let A : Matrix V V K := Matrix.of fun i j => u (i,j)
  have hEval : (fun ij : V × V => A ij.1 ij.2) = u := by funext ij; cases ij; rfl
  rw [← hEval, map_mul] at hu
  exact ⟨A, left_ne_zero_of_mul hu, (shiftSpectrumGuard_ne_zero_iff B A).mp (right_ne_zero_of_mul hu)⟩

#print axioms fixedP_simultaneous_simple_spectrum
end RectangularH3.SharedSpine
