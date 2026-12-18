import SmallWideCoreCrossChartData150

namespace RectangularH3.FortyEight.SmallWide

/-- Every selected one-dimensional row image is injective for both
literal quotient charts of the first ordered certificate. -/
theorem source_marked_nonzero150 (i : Fin 6) :
    ∃ d : Fin 3, (Fsource150 (i.castLE (by decide)) d : ℂ) ≠ 0 := by
  have h (i : Fin 6) : ∃ d : Fin 3, Fsource150 (i.castLE (by decide)) d ≠ 0 := by
    revert i
    decide
  obtain ⟨d,hd⟩ := h i
  exact ⟨d,Int.cast_ne_zero.mpr hd⟩

theorem target_marked_nonzero150 (i : Fin 6) :
    ∃ d : Fin 3, (Ftarget150 (i.castLE (by decide)) d : ℂ) ≠ 0 := by
  have h (i : Fin 6) : ∃ d : Fin 3, Ftarget150 (i.castLE (by decide)) d ≠ 0 := by
    revert i
    decide
  obtain ⟨d,hd⟩ := h i
  exact ⟨d,Int.cast_ne_zero.mpr hd⟩

#print axioms source_marked_nonzero150
#print axioms target_marked_nonzero150
end RectangularH3.FortyEight.SmallWide
