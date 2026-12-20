import ActualNarrowChild

namespace RectangularH3.Backwards107.Parametric

theorem instant_h3_with_narrow {tail : ℕ → ℕ → Prop}
    (hThird : ∀ {a b : ℕ}, 4≤a → a≤b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1))
    (hRows : PaperRows tail full) : H3Exact :=
  (exact_parent_iff_residual_after_narrow hThird).2 hRows

#print axioms instant_h3_with_narrow
end RectangularH3.Backwards107.Parametric
