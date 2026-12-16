import Narrow27U0
import SplitGridBatch27

namespace RectangularH3.SplitBatch27
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Every listed upper-34 endpoint has a genuine integer-grid witness.
The membership test covers 962 distinct top triples. -/
theorem narrow_first {a b c : ℕ} (ha : a < 32) (hb : b < 128)
    (h : a+32*b+4096*c ∈ Narrow27U0Keys) :
    GridSpan a b c (expected a b c) :=
  Narrow27U0Proof.key ha hb h

theorem first_example : GridSpan 13 13 43 109 :=
  narrow_first (a:=13) (b:=13) (c:=43) (by decide) (by decide) (by decide +kernel)

#print axioms narrow_first
#print axioms first_example
end RectangularH3.SplitBatch27
