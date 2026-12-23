import BoxAMixedNumericAll1302
import BoxANumericBridge1302
namespace RectangularH3.Backwards107

/-- Every one of the original 558 width codes is checked, with the exact
accepted BoxATags1225 arithmetic predicate. No source tag has changed. -/
theorem boxA_full_hcheck1302 : ∀ a b, 13≤a → a≤24 → a≤b → b≤64 →
    boxAWidthCheck1225 a b (boxAMixedNumericCode1302 a b) = true := by
  intro a b ha hA hab hb
  exact boxAWidth_of_num1302 (boxAMixedAllNumericCheck1302 ha hA hab hb)

#print axioms boxA_full_hcheck1302
end RectangularH3.Backwards107
