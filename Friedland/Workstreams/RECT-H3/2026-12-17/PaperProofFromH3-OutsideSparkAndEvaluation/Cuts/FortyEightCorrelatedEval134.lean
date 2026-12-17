import FortyEightNormalizeCut134
import CorrelatedEvaluationArchive133

/-! Evaluation inequality (8) for actual moving cut subspaces, without
a supplied pivot chart. The same cuts are used in the rank and evaluation
maps. -/
namespace RectangularH3.FortyEight
open Module Submodule Set Matrix
noncomputable section
variable {K E A I : Type*} [CommRing K] [Field E] [Infinite E] [Algebra K E]
  [Fintype I] [Fintype A] {n : ℕ}

def evalParentForms134 {q : Fin n → ℕ} (parent : ∀ t, Fin (q t) → A → K)
    (t : Fin n) (j : Fin (q t)) : Dual E (A → E) :=
  dotProductBilin E E (algebraMap K E ∘ parent t j)

theorem actual_cut_evaluation134 (q : Fin n → ℕ)
    (parent : ∀ t, Fin (q t) → A → K)
    (hParent : ∀ t, LinearIndependent E (evalParentForms134 (E := E) parent t))
    (C : Fin n → Submodule E (Dual E (A → E)))
    (hC : ∀ t, C t ≤ span E (range (evalParentForms134 (E := E) parent t)))
    (z : I → A → E) (hz : AlgebraicIndependent K (fun a : I × A => z a.1 a.2)) :
    min (finrank E (productSpace C))
      (Fintype.card I - ∑ t, (q t-finrank E (C t))*finrank E (C t)) ≤
      finrank E ((productSpace C).map (evaluationOn27 z)) := by
  classical
  choose pivot Y hp hspan using (fun t =>
    cut_frame134 (evalParentForms134 (E := E) parent t) (hParent t) (C t) (hC t) rfl)
  exact chart_kernel27 q (fun t => finrank E (C t)) pivot Y hp parent C hspan z hz

#print axioms actual_cut_evaluation134
end
end RectangularH3.FortyEight
