import Early48Link
import Early48BatchPilot
import Early48BatchA13G00
import Early48BatchA13G01
import Early48BatchA14G00
import Early48BatchA14G01

/-! Concrete specialization, using only individually verified receipts.
The omission clauses are exact equivalences; they do not classify an
unpaid cell as an obstruction. -/
namespace RectangularH3.Middle48.AtlasPair
open Middle29 Middle36.Census Middle37 Middle47 SplitBatch27.Upper35
variable {a b c : ℕ}

def atlas := ((wordsPilot ++ wordsA13G00) ++ (wordsA13G01 ++ (wordsA14G00 ++ wordsA14G01)))
theorem trusted : Trust atlas := (Trust.append (Trust.append (from_charts validPilot) (from_charts validA13G00)) (Trust.append (from_charts validA13G01) (Trust.append (from_charts validA14G00) (from_charts validA14G01))))

theorem grid (h : Strict a b c) (hk : deficit a b c∈keysAt atlas a b) :
    GridSpan a b c (expected a b c) :=
  lookup trusted h hk

theorem remainder (h : Wing a b) : DeficitEnds a b ↔
    ∀ d∈left atlas a b, GridSpan a b (endFor a b d) (expected a b (endFor a b d)) :=
  left_iff trusted h

theorem external (w : Wing a b) (h : Strict a b c)
    (hc : 2 * L a b ≤ c + 5) (hd : deficit a b c ≤ 3*b)
    (hf : deficit a b c∉left atlas a b) : GridSpan a b c (expected a b c) :=
  outside trusted w h hc hd hf

theorem original : H3Exact ↔
    ∀ a b c, Strict a b c → front.hit a b c=false →
      deficit a b c∉keysAt atlas a b → GridSpan a b c (expected a b c) :=
  restricted trusted

#print axioms trusted
#print axioms grid
#print axioms remainder
#print axioms external
#print axioms original
end RectangularH3.Middle48.AtlasPair
