import SharedSpineFixedPSection
import Mathlib.Algebra.MvPolynomial.Eval

namespace RectangularH3.SharedSpine
open Matrix
variable {K V D J σ : Type*} [Field K] [Fintype V] [Fintype D]
    [Fintype J] [DecidableEq J]

theorem fixedP_section_eval_coefficients
    (P : Matrix D V K) (L : Matrix J J K)
    (A₀ : Matrix V V K) (E : Matrix V J K)
    (Z : Matrix J V (MvPolynomial σ K)) (Θ : Matrix J D (MvPolynomial σ K)) :
    ∀ x : σ → K, MvPolynomial.eval x (Z * E.map (MvPolynomial.C : K →+* MvPolynomial σ K)).det =
        (Z.map (MvPolynomial.eval x) * E).det ∧
      (fixedPSectionNumerator Z Θ (P.map (MvPolynomial.C : K →+* MvPolynomial σ K))
        (L.map (MvPolynomial.C : K →+* MvPolynomial σ K))
        (A₀.map (MvPolynomial.C : K →+* MvPolynomial σ K))
        (E.map (MvPolynomial.C : K →+* MvPolynomial σ K))).map (MvPolynomial.eval x) =
      fixedPSectionNumerator (Z.map (MvPolynomial.eval x)) (Θ.map (MvPolynomial.eval x)) P L A₀ E := by
  classical
  let C : K →+* MvPolynomial σ K := MvPolynomial.C
  let δ := (Z * E.map C).det
  let U := fixedPSectionNumerator Z Θ (P.map C) (L.map C) (A₀.map C) (E.map C)
  have hδ (x : σ → K) : MvPolynomial.eval x δ = (Z.map (MvPolynomial.eval x) * E).det := by
    rw [show MvPolynomial.eval x δ = ((Z * E.map C).map (MvPolynomial.eval x)).det from
      (MvPolynomial.eval x).map_det _]
    congr 1
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp [C, Matrix.map_apply]
  have hv (x : σ → K) : U.map (MvPolynomial.eval x) =
      fixedPSectionNumerator (Z.map (MvPolynomial.eval x)) (Θ.map (MvPolynomial.eval x)) P L A₀ E := by
    let ev := MvPolynomial.eval x
    have hA : (A₀.map C).map ev = A₀ := by ext i j; exact MvPolynomial.eval_C _
    have hE : (E.map C).map ev = E := by ext i j; exact MvPolynomial.eval_C _
    have hP : (P.map C).map ev = P := by ext i j; exact MvPolynomial.eval_C _
    have hL : (L.map C).map ev = L := by ext i j; exact MvPolynomial.eval_C _
    have had (M : Matrix J J (MvPolynomial σ K)) :
        M.adjugate.map ev = (M.map ev).adjugate := ev.map_adjugate M
    change U.map ev = fixedPSectionNumerator (Z.map ev) (Θ.map ev) P L A₀ E
    simp only [U, fixedPSectionNumerator, Matrix.map_add _ (map_add ev),
      Matrix.map_sub _ (map_sub ev), Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul ev),
      ev.map_det, RingHom.mapMatrix_apply, had, hA, hE, hP, hL]
  exact fun x => ⟨hδ x, hv x⟩

#print axioms fixedP_section_eval_coefficients
end RectangularH3.SharedSpine
