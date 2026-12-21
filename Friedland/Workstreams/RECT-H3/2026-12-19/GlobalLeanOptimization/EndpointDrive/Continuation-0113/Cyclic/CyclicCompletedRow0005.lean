import CyclicFillKernel0005
import CyclicLocalCompletion0005
import CyclicZeroRaw0005
import CyclicRawHeadData2342

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial

abbrev CyclicHeadRowLabel0005 (g : Fin 25) :=
  (Fin (M g.val) × Fin 75) ⊕ (Fin 47 × (Fin (M g.val) ⊕ Fin (M (ownerPrev2320 g).val)))

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (dest : Fin 25 → G → Fin 25)

noncomputable def cyclicCompletedRow0005 (g : Fin 25) : Matrix (Fin 47 × Fin 75)
    (CyclicHeadRowLabel0005 g ⊕ CyclicCompletionLabel0005) (MvPolynomial RawYZ2320 ℂ) :=
  Matrix.fromCols
    (cyclicFill0005
      (fun j l => MvPolynomial.X (rawYIndex2320 (nativeLabel g j) l))
      (Sum.elim
        (fun j l => MvPolynomial.X (rawZIndex2320 (nativeLabel g j) l))
        (fun j l => MvPolynomial.X (rawZIndex2320 (nativeLabel (ownerPrev2320 g) j) l))))
    ((cyclicCompletionRow0005 A center speed dest g).map forgetAux0005.toRingHom)

theorem eval_cyclic_completed_row0005 (g : Fin 25) (t : RawYZ2320 → ℂ) :
    (cyclicCompletedRow0005 A center speed dest g).map (eval t) =
      Matrix.fromCols
        (cyclicFill0005 (yBank2320 t g) (Sum.elim (zBank2320 t g)
          (zBank2320 t (ownerPrev2320 g))))
        ((cyclicCompletionRow0005 A center speed dest g).map (eval (physicalSeed2342 t))) := by
  ext q j
  rcases j with j|j
  · rcases j with ⟨i,k⟩ | ⟨l,j⟩
    · by_cases h : q.2 = k <;>
        simp [cyclicCompletedRow0005, Matrix.fromCols, cyclicFill0005, yBank2320, h]
    · rcases j with j|j <;> by_cases h : q.1 = l <;>
        simp [cyclicCompletedRow0005, Matrix.fromCols, cyclicFill0005, zBank2320, h]
  · exact eval_forget_aux0005 t _

theorem cyclic_completed_row_onto0005 {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (g : Fin 25) (t : RawYZ2320 → ℂ)
    (P : (Fin 47 → ℂ) →ₗ[ℂ] U) (Q : (Fin 75 → ℂ) →ₗ[ℂ] W)
    (hp : Function.Surjective P) (hq : Function.Surjective Q)
    (hpy : P.ker ≤ yRemoved2320 t g) (hqz : Q.ker ≤ zRemoved2320 t g)
    (h : Function.Surjective (cyclicProjectedCompletion0005 A center speed dest g t P Q)) :
    Function.Surjective ((cyclicCompletedRow0005 A center speed dest g).map (eval t)).mulVec := by
  rw [eval_cyclic_completed_row0005]
  exact filled_matrix_surjective0005 _ _ _
    (fill_contains_quotient_ker0005 _ _ P Q hp hq hpy hqz) h

theorem cyclic_completed_rows_common0005
    (h : ∀ g, ∃ t : RawYZ2320 → ℂ,
      Function.Surjective ((cyclicCompletedRow0005 A center speed dest g).map (eval t)).mulVec) :
    ∃ t : RawYZ2320 → ℂ, G29RawFrame2320 t ∧ ∀ g,
      Function.Surjective ((cyclicCompletedRow0005 A center speed dest g).map (eval t)).mulVec := by
  have : Infinite ℂ := Infinite.of_injective (fun n : Nat => (n : ℂ)) Nat.cast_injective
  have hg := Contact.generic_forall (fun g =>
    Contact.generic_surjective (cyclicCompletedRow0005 A center speed dest g) (h g))
  exact (g29_raw_frame_generic2320.and hg).nonempty

#print axioms cyclic_completed_row_onto0005
#print axioms cyclic_completed_rows_common0005
end RectangularH3.G29OneTarget
