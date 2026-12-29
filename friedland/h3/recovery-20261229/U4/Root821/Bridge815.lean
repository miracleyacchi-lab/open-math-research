import Walk810
import Mini812
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 150000

theorem scan815 (l e c r j:ℕ) : Mini.scan717 l e c r j=scan717 l e c r j := by
  unfold Mini.scan717 scan717
  apply congrArg (List.all (List.range (2*j)))
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [Mini.probe812,Mini.test812,clip717,Paper89.bounded,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,←not_le,imp_iff_not_or]
  rw [or_assoc]
  rfl

theorem cell815 (a b l j f h:ℕ) : Mini.cell812 a b l j f h=cell807 a b l j f h := by
  simp only [Mini.cell812,cell807,Mini.rescue812,rescue807,Mini.last812,last807,scan815]
  rfl

theorem walk815 (t a b l j f h:ℕ) : Mini.walk812 t a b l j f h=walk807 t a b l j f h := by
  induction t generalizing f h with
  | zero => exact cell815 a b l j f h
  | succ t ih => simp only [Mini.walk812,walk807,cell815,ih]
#print axioms walk815
end RectangularH3.Upper.Ridge.Fine
