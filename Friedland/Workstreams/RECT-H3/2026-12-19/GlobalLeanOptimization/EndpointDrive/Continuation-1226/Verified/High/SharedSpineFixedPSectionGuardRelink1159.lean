import SharedSpineFixedPAdmissibleCenterRelink1159
import SharedSpineFixedPSpectrumLight1159
import SharedSpineFixedPNormalizedSection
import SharedSpineFixedPSectionEvaluation

namespace RectangularH3.SharedSpine
open Matrix
variable {K V D I J σ : Type*} [Field K] [CharZero K]
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

/-- On the exact centered polynomial section in the full frame parameters, multiply
the true rank/directness/spectrum guards with independent Q's pullback. Q need not
be nonzero at the center. The pencil at the resulting point still has the fixed P. -/
theorem fixedP_section_admissible_guard
    (P : Matrix D V K) (lam : I → K) (L : Matrix J J K)
    (B A₀ : Matrix V V K) (E : Matrix V J K)
    (Z : Matrix J V (MvPolynomial σ K)) (Θ : Matrix J D (MvPolynomial σ K))
    (x₀ : σ → K)
    (hPivot₀ : Z.map (MvPolynomial.eval x₀) * E = 1)
    (hEq₀ : Z.map (MvPolynomial.eval x₀) * A₀ + Θ.map (MvPolynomial.eval x₀) * P =
      L * Z.map (MvPolynomial.eval x₀))
    (hRank₀ : ∀ i, Function.Injective (fixedPBatchPencil P (lam i) A₀).mulVec)
    (hDirect₀ : Function.Injective (fixedPDirectnessMatrix P lam A₀).mulVec)
    (hSpec₀ : (A₀-B).charpoly.Separable) :
    ∃ G : MvPolynomial σ K, G ≠ 0 ∧ ∀ x : σ → K, MvPolynomial.eval x G ≠ 0 →
      ∃ (Δ : K) (A : Matrix V V K),
        Δ = (Z.map (MvPolynomial.eval x) * E).det ∧ Δ ≠ 0 ∧ 
        Z.map (MvPolynomial.eval x) * A + Θ.map (MvPolynomial.eval x) * P =
          L * Z.map (MvPolynomial.eval x) ∧
        (∀ i, Function.Injective (fixedPBatchPencil (Δ • P) (Δ * lam i) (Δ • A)).mulVec) ∧
        Function.Injective (fixedPDirectnessMatrix (Δ • P) (Δ * lam ·) (Δ • A)).mulVec ∧
        ((Δ • A) - Δ • B).charpoly.Separable := by
  classical
  let C : K →+* MvPolynomial σ K := MvPolynomial.C
  let δ := (Z * E.map C).det
  let U := fixedPSectionNumerator Z Θ (P.map C) (L.map C) (A₀.map C) (E.map C)
  let N i := fixedPBatchPencil (δ • P.map C) (δ * C (lam i)) U
  let J₁ := fixedPDirectnessMatrix (δ • P.map C) (fun i => δ * C (lam i)) U
  let Spec := matrixSpectrumGuardLight1159 (U - δ • B.map C)
  have hδ (x : σ → K) : MvPolynomial.eval x δ = (Z.map (MvPolynomial.eval x) * E).det :=
    (fixedP_section_eval_coefficients P L A₀ E Z Θ x).1
  have hv (x : σ → K) : U.map (MvPolynomial.eval x) =
      fixedPSectionNumerator (Z.map (MvPolynomial.eval x)) (Θ.map (MvPolynomial.eval x)) P L A₀ E :=
    (fixedP_section_eval_coefficients P L A₀ E Z Θ x).2
  have hd₀ : MvPolynomial.eval x₀ δ = 1 := by rw [hδ, hPivot₀, Matrix.det_one]
  have hu₀ : U.map (MvPolynomial.eval x₀) = A₀ := by
    rw [hv, fixedP_prescription_at_actual_reference _ _ _ _ _ _ hEq₀,
      hPivot₀, Matrix.det_one, one_smul]
  have hsc (x : σ → K) (M : Matrix D V K) :
      (δ • M.map C).map (MvPolynomial.eval x) = MvPolynomial.eval x δ • M := by
    ext a b
    simp [C]
  have hN (x : σ → K) (i : I) :
      (N i).map (MvPolynomial.eval x) =
        fixedPBatchPencil (MvPolynomial.eval x δ • P)
          (MvPolynomial.eval x δ * lam i) (U.map (MvPolynomial.eval x)) := by
    unfold N
    rw [fixedPBatchPencil_map, hsc, map_mul]
    congr 1
    simp [C]
  have hJ (x : σ → K) : J₁.map (MvPolynomial.eval x) =
      fixedPDirectnessMatrix (MvPolynomial.eval x δ • P)
        (fun i => MvPolynomial.eval x δ * lam i) (U.map (MvPolynomial.eval x)) := by
    unfold J₁
    rw [fixedPDirectnessMatrix_map, hsc]
    congr 1
    funext i
    simp [C]
  have hsMap (x : σ → K) :
      (U - δ • B.map C).map (MvPolynomial.eval x) =
        U.map (MvPolynomial.eval x) - MvPolynomial.eval x δ • B := by
    ext i j
    simp [C]
  have hs₀ : MvPolynomial.eval x₀ Spec ≠ 0 := by
    change MvPolynomial.eval x₀ (matrixSpectrumGuardLight1159 (U - δ • B.map C)) ≠ 0
    rw [matrixSpectrumGuardLight_ne_zero_iff1159, hsMap, hd₀, hu₀, one_smul]
    exact hSpec₀
  obtain ⟨g, hg₀, hg⟩ := fixedP_guard_of_literal_injective J₁ x₀
    (by rw [hJ, hd₀, hu₀, one_smul]; simpa only [one_mul] using hDirect₀)
  choose p hp₀ hp using fun i => fixedP_guard_of_literal_injective (N i) x₀
    (by rw [hN, hd₀, hu₀, one_smul, one_mul]; exact hRank₀ i)
  let G := δ * (Spec * (g * ∏ i, p i))
  have hOther : G ≠ 0 := by
    intro hz
    have he := congrArg (MvPolynomial.eval x₀) hz
    simp only [G, map_mul, map_prod, map_zero] at he
    exact (mul_ne_zero (by rw [hd₀]; exact one_ne_zero)
      (mul_ne_zero hs₀ (mul_ne_zero hg₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hp₀ i))))) he
  refine ⟨G,hOther,?_⟩
  intro x hRest
  simp only [G, map_mul, map_prod] at hRest
  have hδx := left_ne_zero_of_mul hRest
  have hSx := left_ne_zero_of_mul (right_ne_zero_of_mul hRest)
  have hGx := left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hRest))
  have hPx := right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hRest))
  let Δ := MvPolynomial.eval x δ
  let A := Δ⁻¹ • U.map (MvPolynomial.eval x)
  have hA : Δ • A = U.map (MvPolynomial.eval x) := by
    have hΔ : Δ ≠ 0 := hδx
    simp only [A, smul_smul, mul_inv_cancel₀ hΔ, one_smul]
  refine ⟨Δ, A, hδ x, hδx, ?_, ?_, ?_, ?_⟩
  · simpa only [A, Δ, hδ, hv] using fixedP_prescription_divide
      (Z.map (MvPolynomial.eval x)) (Θ.map (MvPolynomial.eval x)) P L A₀ E
      (hδ x ▸ hδx)
  · intro i
    rw [hA, ← hN x i]
    exact hp i x ((Finset.prod_ne_zero_iff.mp hPx) i (Finset.mem_univ i))
  · rw [hA, ← hJ x]
    exact hg x hGx
  · rw [hA, ← hsMap x]
    exact (matrixSpectrumGuardLight_ne_zero_iff1159 x _).mp hSx

#print axioms fixedP_section_admissible_guard
end RectangularH3.SharedSpine
