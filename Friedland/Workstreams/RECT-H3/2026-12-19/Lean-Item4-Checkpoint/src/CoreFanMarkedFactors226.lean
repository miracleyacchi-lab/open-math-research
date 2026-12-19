import CoreFanCanonicalFrame222

/-! Local variables are precisely the two original factors of each
rank-one marked product. Quotient entries are polynomial in these
coordinates, not added variables. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153
open scoped BigOperators
noncomputable section
abbrev CoreMarkIndex226 (R p n : ℕ) := (Fin R × Fin p) ⊕ (Fin R × Fin n)
variable {R p n q : ℕ}
abbrev MarkPoly226 (R p n : ℕ) := MvPolynomial (CoreMarkIndex226 R p n) ℂ

def coreMarkX226 (l : Fin R) (i : Fin p) : MarkPoly226 R p n := X (.inl (l,i))
def coreMarkY226 (l : Fin R) (j : Fin n) : MarkPoly226 R p n := X (.inr (l,j))

def coreMarks226 (x : Fin R → Fin p → ℂ) (y : Fin R → Fin n → ℂ) :
    CoreMarkIndex226 R p n → ℂ :=
  Sum.elim (fun ij => x ij.1 ij.2) (fun ij => y ij.1 ij.2)

def coreMarkRows226 : Matrix (Fin R) (Fin p × Fin n) (MarkPoly226 R p n) :=
  fun l ij => coreMarkX226 l ij.1 * coreMarkY226 l ij.2

def coreMarkFrame226 (e : (Fin p × Fin n) ≃ Fin R ⊕ Fin q) :
    Matrix (Fin p × Fin n) (Fin q) (MarkPoly226 R p n) :=
  rawKernelFrame coreMarkRows226 e

theorem core_mark_rows_eval226 (x : Fin R → Fin p → ℂ) (y : Fin R → Fin n → ℂ) :
    coreMarkRows226.map (eval (coreMarks226 x y)) =
      (fun l ij => x l ij.1 * y l ij.2 : Matrix (Fin R) (Fin p × Fin n) ℂ) := by
  ext l ij
  simp [coreMarkRows226,coreMarks226,coreMarkX226,coreMarkY226,Matrix.map_apply]

theorem core_mark_frame_exact226 (e : (Fin p × Fin n) ≃ Fin R ⊕ Fin q)
    (x : Fin R → Fin p → ℂ) (y : Fin R → Fin n → ℂ)
    (hp : (pivotLeft (fun l ij => x l ij.1 * y l ij.2) e).det ≠ 0) :
    Contact.Generic (fun z : CoreMarkIndex226 R p n → ℂ =>
      Function.Injective ((coreMarkFrame226 e).map (eval z)).mulVec ∧
      ((coreMarkFrame226 e).map (eval z)).mulVecLin.range =
        (coreMarkRows226.map (eval z)).mulVecLin.ker) := by
  apply core_canonical_frame_open222 _ e (coreMarks226 x y)
  rwa [core_mark_rows_eval226]

#print axioms core_mark_frame_exact226
end
end RectangularH3.FortyEight.SmallWide
