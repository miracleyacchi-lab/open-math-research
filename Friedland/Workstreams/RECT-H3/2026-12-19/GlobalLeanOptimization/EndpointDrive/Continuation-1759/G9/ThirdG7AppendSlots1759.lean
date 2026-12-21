import ThirdG7PathDenominator1759
import Mathlib.Algebra.MvPolynomial.Rename

namespace RectangularH3.ThirdG9
open MvPolynomial
variable {K : Type*} [Field K] {m k : ℕ}

/-- Old coordinates are retained literally at the left of the path.
Only the new free slots are appended; a zero-slot step is allowed. -/
theorem g7_append_old_parameters (t : Fin m → K) (s : Fin k → K)
    (d : MvPolynomial (Fin m) K) :
    eval (Fin.addCases t s) (rename (Fin.castAdd k) d) = eval t d := by
  rw [eval_rename]
  have h : (fun i : Fin (m+k) => Fin.addCases t s i) ∘ Fin.castAdd k = t :=
    funext (fun i => Fin.addCases_left (motive := fun _ => K) (left := t) (right := s) i)
  rw [h]

noncomputable def g7AppendPathMap (d : MvPolynomial (Fin m) K) (k : ℕ) :
    Localization.Away d →+* Localization.Away (rename (Fin.castAdd k) d) :=
  IsLocalization.Away.map _ _ (rename (Fin.castAdd k)).toRingHom d

theorem g7_append_path_specialization
    (d : MvPolynomial (Fin m) K) (t : Fin m → K) (s : Fin k → K)
    (hd : eval t d ≠ 0) (x : Localization.Away d) :
    g7PathEval (rename (Fin.castAdd k) d) (Fin.addCases t s)
      (by rwa [g7_append_old_parameters]) (g7AppendPathMap d k x) =
    g7PathEval d t hd x := by
  let d' := rename (Fin.castAdd k) d
  let t' : Fin (m+k) → K := fun i => Fin.addCases t s i
  have hd' : eval t' d' ≠ 0 := by rwa [g7_append_old_parameters]
  let g := g7AppendPathMap d k
  have hh : (g7PathEval d' t' hd').toRingHom.comp g = (g7PathEval d t hd).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    change g7PathEval d' t' hd' (g (algebraMap _ _ z)) =
      g7PathEval d t hd (algebraMap _ _ z)
    have hf : g (algebraMap _ _ z) = algebraMap _ _ (rename (Fin.castAdd k) z) := by
      simp [g,g7AppendPathMap,IsLocalization.Away.map]
    rw [hf, g7_path_eval_polynomial, g7_path_eval_polynomial, g7_append_old_parameters]
  exact RingHom.congr_fun hh x

theorem g7_append_new_slot_value
    (d : MvPolynomial (Fin m) K) (t : Fin m → K) (s : Fin k → K)
    (hd : eval t d ≠ 0) (i : Fin k) :
    g7PathEval (rename (Fin.castAdd k) d) (Fin.addCases t s)
      (by rwa [g7_append_old_parameters])
      (algebraMap (MvPolynomial (Fin (m+k)) K)
        (Localization.Away (rename (Fin.castAdd k) d)) (X (Fin.natAdd m i))) = s i := by
  rw [g7_path_eval_polynomial, eval_X]
  exact Fin.addCases_right i

#print axioms g7_append_path_specialization
#print axioms g7_append_new_slot_value
end RectangularH3.ThirdG9
