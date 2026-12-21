import CyclicTailZero2342
import CyclicSeedSpans2342
import Mathlib.Tactic.Ring
import CyclicLocalCompletion0005
import CyclicCofactorRead2342
import CyclicCofactorLinear0005
import CyclicNativeCofactorComplete2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped BigOperators TensorProduct

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (dest : Fin 25 → G → Fin 25)

def donorCutBank0005 (t : RawYZ2320 → ℂ) (i : Fin 25)
    (u : Fin (M i.val)) (v : Fin (M i.val) → ℂ) (l : Fin 47) : ℂ :=
  ∑ j, if j ≠ u ∧ A i j = A i u then v j * t (rawYIndex2320 (nativeLabel i j) l) else 0

theorem donor_tail_entry0005 (t : RawYZ2320 → ℂ) (i : Fin 25) (u : Fin (M i.val))
    (w : JIdx2320 i) (q : Fin 47 × Fin 75) :
    eval (physicalSeed2342 t)
      (cyclicCompletionRow0005 A center speed dest (dest i (A i u)) q (.inr ⟨i,u,w⟩)) =
    eval (physicalSeed2342 t) (etaProduct2258 (A i) (center i) (speed i) eta2342 u) *
      donorCutBank0005 A t i u
        (nativeWeight2320 (fun p l => t (rawYIndex2320 p l)) i (Pi.single w 1)) q.1 *
      t (rawZIndex2320 (nativeLabel i u) q.2) := by
  simp only [cyclicCompletionRow0005, Matrix.fromCols, Matrix.of_apply, Sum.elim_inr,
    cyclicTailRow0005, if_true, eq_self]
  rw [cyclic_tail_zero2342]
  have hw (j : Fin (M i.val)) :
      eval (physicalSeed2342 t)
        (nativeWeight2320 (fun p l => MvPolynomial.X (yi2342 p l)) i (Pi.single w 1) j) =
      nativeWeight2320 (fun p l => t (rawYIndex2320 p l)) i (Pi.single w 1) j :=
    native_weight_eval2342 (physicalSeed2342 t) i w j
  simp only [if_true, eq_self, donorCutBank0005, hw]

theorem donor_cut_cofactor_sum0005 (t : RawYZ2320 → ℂ) (i : Fin 25) (u : Fin (M i.val))
    (w : JIdx2320 i → ℂ) (l : Fin 47) :
    donorCutBank0005 A t i u (nativeWeight2320 (fun p l => t (rawYIndex2320 p l)) i w) l =
      ∑ s, w s * donorCutBank0005 A t i u
        (nativeWeight2320 (fun p l => t (rawYIndex2320 p l)) i (Pi.single s 1)) l := by
  simp only [donorCutBank0005]
  have he (j : Fin (M i.val)) :
      (if j ≠ u ∧ A i j = A i u then
        nativeWeight2320 (fun p l => t (rawYIndex2320 p l)) i w j *
          t (rawYIndex2320 (nativeLabel i j) l) else 0) =
      ∑ s, w s * (if j ≠ u ∧ A i j = A i u then
        nativeWeight2320 (fun p l => t (rawYIndex2320 p l)) i (Pi.single s 1) j *
          t (rawYIndex2320 (nativeLabel i j) l) else 0) := by
    by_cases h : j ≠ u ∧ A i j = A i u
    · rw [if_pos h, native_weight_sum0005 (fun p l => t (rawYIndex2320 p l)) i w j, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [if_pos h, mul_assoc]
    · simp [h]
  simp only [he, Finset.mul_sum]
  exact Finset.sum_comm

/-- A coefficient vector from any physical successor-kernel frame gives
its truncated product in the exact Completion row span. The only local
pivot required is the chosen original [Y_next | Y_i pivots], not full
simultaneous genericity of the eventual seed. -/
theorem donor_cut_actual_mem0005 (t : RawYZ2320 → ℂ) (i : Fin 25) (u : Fin (M i.val))
    (v : Fin (M i.val) → ℂ)
    (hc : Function.Injective (center i))
    (hd : (nativePivot2320 (fun p l => t (rawYIndex2320 p l)) i).det ≠ 0)
    (hv : ∃ w : EIdx2320 i → ℂ, ∀ l : Fin 47,
      (∑ j, t (rawYIndex2320 (nativeLabel (ownerNext2320 i) j) l) * w j) +
        (∑ j, t (rawYIndex2320 (nativeLabel i j) l) * v j) = 0) :
    physicalPairCoordinates2320 47 75 (donorCutBank0005 A t i u v ⊗ₜ[ℂ]
      (fun l => t (rawZIndex2320 (nativeLabel i u) l))) ∈
    LinearMap.range ((cyclicCompletionRow0005 A center speed dest (dest i (A i u))).map
      (eval (physicalSeed2342 t))).mulVecLin := by
  classical
  obtain ⟨w,rfl⟩ := native_cofactor_complete_of_det0005 t i hd v hv
  let D := eval (physicalSeed2342 t) (etaProduct2258 (A i) (center i) (speed i) eta2342 u)
  have hD : D ≠ 0 := eta_product_at_zero_ne2258 (A i) (center i) (speed i) eta2342
    (physicalSeed2342 t) u rfl hc
  let B := (cyclicCompletionRow0005 A center speed dest (dest i (A i u))).map (eval (physicalSeed2342 t))
  let S := LinearMap.range B.mulVecLin
  let j (s : JIdx2320 i) : CyclicCompletionLabel0005 := .inr ⟨i,u,s⟩
  have hh := S.sum_mem (fun s (_:s∈Finset.univ) => S.smul_mem (D⁻¹ * w s)
    (matrix_column_mem0005 B (j s)))
  have he :
      (∑ s, (D⁻¹ * w s) • (fun q => B q (j s))) =
        physicalPairCoordinates2320 47 75 (donorCutBank0005 A t i u
          (nativeWeight2320 (fun p l => t (rawYIndex2320 p l)) i w) ⊗ₜ[ℂ]
            (fun l => t (rawZIndex2320 (nativeLabel i u) l))) := by
    funext q
    rw [physical_pair_coordinates_tmul2320, donor_cut_cofactor_sum0005, Finset.sum_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, j, Matrix.map_apply, donor_tail_entry0005]
    apply Finset.sum_congr rfl
    intro s _
    let H := donorCutBank0005 A t i u
      (nativeWeight2320 (fun p l => t (rawYIndex2320 p l)) i (Pi.single s 1)) q.1
    let Z := t (rawZIndex2320 (nativeLabel i u) q.2)
    change (D⁻¹ * w s) * (D * H * Z) = (w s * H) * Z
    calc
      _ = (D⁻¹ * D) * ((w s * H) * Z) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hD, one_mul]
  rw [← he]
  exact hh

#print axioms donor_tail_entry0005
#print axioms donor_cut_cofactor_sum0005
#print axioms donor_cut_actual_mem0005
end RectangularH3.G29OneTarget
