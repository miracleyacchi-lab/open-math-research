import ThirdFiniteGrid102

namespace RectangularH3

/-- The four isolated third-gap forms formerly missing a located
integer-grid certificate, at the unchanged critical rank. -/
theorem third_four_fixtures_critical102 {a b : Nat}
    (h : (a=10 ∧ b=10) ∨ (a=11 ∧ b=16) ∨
         (a=12 ∧ b=12) ∨ (a=12 ∧ b=14)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact third10_grid102
  · exact third11_grid102
  · exact third12sq_grid102
  · exact third12rect_grid102

#print axioms third_four_fixtures_critical102
end RectangularH3
