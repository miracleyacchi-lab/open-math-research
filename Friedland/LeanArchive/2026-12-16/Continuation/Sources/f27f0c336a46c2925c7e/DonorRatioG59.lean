import PhysicalEtaG59
namespace RectangularH3.G59
noncomputable section
variable {a : ℕ}
theorem transverse_unique (i j : Fin a) (h : j ≠ i) (q q' : Bool → ℂ)
    (hi : transverse i q = transverse i q') (hj : transverse j q = transverse j q') :
    q = q' := by
  have hs : (slope j-slope i)*(q false-q' false) = 0 := by
    simp only [transverse] at hi hj
    linear_combination hi - hj
  have he : q false=q' false := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (slope_sub_ne h))
  funext e
  cases e
  · exact he
  · simpa [transverse,he] using hi

/-- The pure donor-endpoint column used by the eta construction has
exactly the signed ratio used in the crossed polynomial block. -/
theorem actual_eta_ratio (i j l : Fin a) (h : j ≠ i) (hl : j ≠ l)
    (q : Bool → ℂ) (hi : transverse i q = 1) (hj : transverse j q = 0) :
    transverse l q = (slope j-slope l)/(slope j-slope i) := by
  obtain ⟨q',h₁,h₂,h₃,_⟩ := moved_edge_projection i j l h hl 1
  rw [transverse_unique i j h q q' (hi.trans h₁.symm) (hj.trans h₂.symm)]
  simpa using h₃
#print axioms actual_eta_ratio
end
end RectangularH3.G59
