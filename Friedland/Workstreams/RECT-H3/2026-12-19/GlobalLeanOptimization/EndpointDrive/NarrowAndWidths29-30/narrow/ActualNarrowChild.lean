import ParametricChildMiddleProbe
import MiddleFinal28

namespace RectangularH3.Backwards107.Parametric

/-- The three actual narrow middle theorems are supplied, and the other
    residual branches remain explicit. No extra narrow hypotheses remain. -/
theorem actual_narrow_middle_endpoint : Middle :=
  ⟨Packet.Lower26.smallLower, SplitBatch27.Narrow.smallUpper34,
    SplitBatch27.Upper35.smallUpper35⟩

theorem reference_child_iff_residual_after_narrow {tail : ℕ → ℕ → Prop}
    (hThird : ∀ {a b : ℕ}, 4≤a → a≤b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1)) :
    Reference.H2 ↔ PaperRows tail child :=
  literal_child_iff_paperRows hThird actual_narrow_middle_endpoint

theorem exact_parent_iff_residual_after_narrow {tail : ℕ → ℕ → Prop}
    (hThird : ∀ {a b : ℕ}, 4≤a → a≤b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1)) :
    H3Exact ↔ PaperRows tail full :=
  literal_h3_iff_paperRows hThird actual_narrow_middle_endpoint

#print axioms actual_narrow_middle_endpoint
#print axioms reference_child_iff_residual_after_narrow
#print axioms exact_parent_iff_residual_after_narrow

end RectangularH3.Backwards107.Parametric
