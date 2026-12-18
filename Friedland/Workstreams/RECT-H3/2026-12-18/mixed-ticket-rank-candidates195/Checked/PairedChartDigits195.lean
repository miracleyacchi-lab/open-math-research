import PairedOverlapNormalize194
import TwoTicketNumeric188
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod

namespace RectangularH3.SmallWide.Split188
open Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153

instance prime65521ForChart195 : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

/-- A checked pair of explicit chart blocks gives the literal chart
as soon as their two ordered projections have been identified. -/
def normalizeChartOfDigits195 {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) Q) (e : Fin n ≃ Fin m ⊕ Fin k)
    (P U B I : Digits)
    (normal : ∀ i : Fin m, ∀ j : Fin k,
      (checkMul m P U i.val j.val + digit B i.val j.val) % 65521 = 0)
    (inv : ∀ i j : Fin m, checkMul m P I i.val j.val = if i=j then 1 else 0)
    (pivot : pivotLeft A e = matrixOf P) (rest : pivotRight A e = matrixOf B) :
    CheckedNormalizedChart194 A e where
  upper := matrixOf U
  norm := by rw [pivot,rest]; exact check_normal_sound P U B normal
  full := by
    have h : Fact (1 < (65521 : ℕ)) := ⟨by decide⟩
    rw [pivot]
    exact det_ne_of_rightInverse (check_inverse_sound P I inv)

#print axioms normalizeChartOfDigits195
end RectangularH3.SmallWide.Split188
