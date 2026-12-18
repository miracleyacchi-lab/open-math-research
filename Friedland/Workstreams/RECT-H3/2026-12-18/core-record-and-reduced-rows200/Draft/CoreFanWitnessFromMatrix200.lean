import CoreFanSameBase199
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Turn a literal quotient matrix and its original pair-product
matrix into the base witness consumed by the same-base lemma.
The old products are not reconstructed from the dimension alone. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix

noncomputable def coreFanBaseWitness_of_matrix200 {p h B E : ℕ} {Q : Type*}
    [Fintype Q] [DecidableEq Q] (core : Fin h ↪ Fin p)
    (M : Matrix Q (Fin p × Fin B) ℂ)
    (x : Fin (p*B-E) → Fin p → ℂ)
    (y : Fin (p*B-E) → Fin B → ℂ)
    (hAnn : M * (Matrix.of (fun ij l => x l ij.1 * y l ij.2) :
      Matrix (Fin p × Fin B) (Fin (p*B-E)) ℂ) = 0)
    (hRad : Function.Surjective
      ((Matrix.of (fun ij l => x l ij.1 * y l ij.2) :
        Matrix (Fin p × Fin B) (Fin (p*B-E)) ℂ)ᵀ).mulVec)
    (hOnto : Function.Surjective
      (Matrix.of (fun q (v : Fin h × Fin B) => M q (core v.1,v.2))).mulVec) :
    CoreFanBaseWitness199 (B:=B) (E:=E) Q core := by
  classical
  let A : Matrix (Fin p × Fin B) (Fin (p*B-E)) ℂ := Matrix.of (fun ij l => x l ij.1*y l ij.2)
  let F (i : Fin p) : Matrix Q (Fin B) ℂ := Matrix.of (fun q j => M q (i,j))
  have hI : Function.Injective A.mulVec := by
    obtain ⟨J,hJ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hRad
    have he : Jᵀ*A=1 := by simpa using congrArg Matrix.transpose hJ
    intro u v eq
    have ht := congrArg (fun z => Jᵀ.mulVec z) eq
    simpa only [Matrix.mulVec_mulVec,he,Matrix.one_mulVec] using ht
  have hOld : LinearIndependent ℂ (fun l => productVector196 (x l) (y l)) := by
    simpa only [A,Matrix.col,Matrix.of_apply,productVector196] using
      (Matrix.mulVec_injective_iff.mp hI)
  refine ⟨F,x,y,hOnto,hOld,?_⟩
  intro l
  have hPr : A.mulVec (Pi.single l 1) = productVector196 (x l) (y l) := by
    rw [Matrix.mulVec_single_one]
    rfl
  have heq := congrArg (fun C : Matrix Q (Fin (p*B-E)) ℂ => C.mulVec (Pi.single l 1)) hAnn
  rw [←Matrix.mulVec_mulVec,Matrix.zero_mulVec,hPr] at heq
  rw [coreBlockMap_apply197]
  funext q
  simpa only [F,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Finset.sum_apply,Matrix.of_apply] using congrFun heq q

#print axioms coreFanBaseWitness_of_matrix200
end RectangularH3.FortyEight.SmallWide
