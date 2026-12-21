import SharedSpineSylvesterLight1159

namespace RectangularH3.SharedSpine
open Matrix Polynomial
variable {K V : Type*} [Field K] [CharZero K] [Fintype V] [DecidableEq V]

/-- Fixed dimensions for evaluation: the characteristic polynomial is
monic of dimension degree, including dimension zero. -/
noncomputable def matrixSpectrumGuardLight1159 {σ : Type*}
    (A : Matrix V V (MvPolynomial σ K)) : MvPolynomial σ K :=
  (lightSylvester1159 A.charpoly A.charpoly.derivative (Fintype.card V) (Fintype.card V - 1)).det

omit [CharZero K] in
theorem matrixSpectrumGuardLight_eval1159 {σ : Type*} (x : σ → K)
    (A : Matrix V V (MvPolynomial σ K)) :
    MvPolynomial.eval x (matrixSpectrumGuardLight1159 A) =
      (lightSylvester1159 (A.map (MvPolynomial.eval x)).charpoly
        (A.map (MvPolynomial.eval x)).charpoly.derivative
        (Fintype.card V) (Fintype.card V-1)).det := by
  unfold matrixSpectrumGuardLight1159
  rw [RingHom.map_det]
  change ((lightSylvester1159 A.charpoly A.charpoly.derivative
    (Fintype.card V) (Fintype.card V-1)).map (MvPolynomial.eval x)).det = _
  rw [← lightSylvester_map1159, ← Polynomial.derivative_map, ← Matrix.charpoly_map]

theorem matrixSpectrumGuardLight_ne_zero_iff1159 {σ : Type*} (x : σ → K)
    (A : Matrix V V (MvPolynomial σ K)) :
    MvPolynomial.eval x (matrixSpectrumGuardLight1159 A) ≠ 0 ↔
      (A.map (MvPolynomial.eval x)).charpoly.Separable := by
  rw [matrixSpectrumGuardLight_eval1159]
  let M := A.map (MvPolynomial.eval x)
  by_cases he : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp he
    have hcard : Fintype.card (Fin (Fintype.card V + (Fintype.card V - 1))) = 0 := by simp
    rw [Matrix.det_eq_one_of_card_eq_zero hcard]
    simp [Matrix.charpoly_isEmpty]
  · have hg : M.charpoly.derivative ≠ 0 :=
      (Polynomial.derivative_ne_zero).mpr (by rw [Matrix.charpoly_natDegree_eq_dim]; exact he)
    have hn := lightSylvester_det_ne_zero_iff1159 M.charpoly M.charpoly.derivative M.charpoly_monic hg
    rw [Polynomial.natDegree_derivative, Matrix.charpoly_natDegree_eq_dim] at hn
    exact hn

noncomputable def shiftSpectrumGuardLight1159 (B : Matrix V V K) : MvPolynomial (V × V) K :=
  matrixSpectrumGuardLight1159 (Matrix.of fun i j => MvPolynomial.X (i,j) - MvPolynomial.C (B i j))

theorem shiftSpectrumGuardLight_ne_zero_iff1159 (B A : Matrix V V K) :
    MvPolynomial.eval (fun ij => A ij.1 ij.2) (shiftSpectrumGuardLight1159 B) ≠ 0 ↔
      (A-B).charpoly.Separable := by
  rw [shiftSpectrumGuardLight1159, matrixSpectrumGuardLight_ne_zero_iff1159]
  have h : (Matrix.of fun i j => MvPolynomial.X (i,j) - MvPolynomial.C (B i j)).map
      (MvPolynomial.eval fun ij => A ij.1 ij.2) = A - B := by
    ext i j
    simp [Matrix.map_apply]
  rw [h]

theorem fixedP_simultaneous_simple_spectrum_light1159 (B : Matrix V V K)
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
  have hS : shiftSpectrumGuardLight1159 B ≠ 0 := by
    intro h
    have he := (shiftSpectrumGuardLight_ne_zero_iff1159 B (Matrix.diagonal d + B)).mpr
      (by simpa only [add_sub_cancel_right] using hs)
    exact he (by rw [h, map_zero])
  have hp : G * shiftSpectrumGuardLight1159 B ≠ 0 := mul_ne_zero hG hS
  obtain ⟨u, hu⟩ : ∃ u, MvPolynomial.eval u (G * shiftSpectrumGuardLight1159 B) ≠ 0 := by
    by_contra! hn
    apply hp
    apply MvPolynomial.funext
    simpa only [map_zero] using hn
  let A : Matrix V V K := Matrix.of fun i j => u (i,j)
  have hEval : (fun ij : V × V => A ij.1 ij.2) = u := by funext ij; cases ij; rfl
  rw [← hEval, map_mul] at hu
  exact ⟨A, left_ne_zero_of_mul hu, (shiftSpectrumGuardLight_ne_zero_iff1159 B A).mp (right_ne_zero_of_mul hu)⟩

#print axioms fixedP_simultaneous_simple_spectrum_light1159
end RectangularH3.SharedSpine
