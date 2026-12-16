import MatchingSliceRows

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet

noncomputable section
variable {a b c r : ℕ}

/-- Coupled transfer before choosing edge factors: arbitrary third-factor
motions are allowed, but each crossed column uses the actual single common
difference of the two owner motions. -/
theorem crossed_motion (x : ListOf r a) (y : ListOf r b) (z V : ListOf r c)
    (i j : Fin r) (hz : z i = z j) :
    box (x i) (y j) (V i - V j) ∈ thirdLimit x y z V :=
  crossed x y z V i j _ 1 one_ne_zero hz (by rw [one_smul])

def coupledGenerators (x : ListOf r a) (y : ListOf r b) (z V : ListOf r c) :
    Set (Ambient a b c) :=
  {T | (∃ i u, T = box u (y i) (z i)) ∨
       (∃ i v, T = box (x i) v (z i)) ∨
       (∃ i w, T = box (x i) (y i) w) ∨
       (∃ i j, z i = z j ∧ T = box (x i) (y j) (V i - V j))}

theorem coupled_span_le (x : ListOf r a) (y : ListOf r b) (z V : ListOf r c) :
    Submodule.span ℂ (coupledGenerators x y z V) ≤ thirdLimit x y z V := by
  apply Submodule.span_le.mpr
  rintro T (⟨i,u,rfl⟩ | ⟨i,v,rfl⟩ | ⟨i,w,rfl⟩ | ⟨i,j,h,rfl⟩)
  · exact owner_left x y z V i u
  · exact owner_right x y z V i v
  · exact ordinary x y z V i w
  · exact crossed_motion x y z V i j h

/-- Genuine integer-grid witness follows from spanning by the coupled rows;
the theorem neither postulates independent edge columns nor replaces the
coupled span with separate receiver rank tests. -/
theorem grid_of_coupled_span (x : ListOf r a) (y : ListOf r b) (z V : ListOf r c)
    (h : Submodule.span ℂ (coupledGenerators x y z V) = ⊤) :
    GridSpan a b c r := by
  have ht : thirdLimit x y z V = ⊤ := by
    apply top_unique
    rw [← h]
    exact coupled_span_le x y z V
  obtain ⟨e,_,he⟩ := exists_top ht
  exact grid_of_complex (complex_of_top _ _ _ he)

#print axioms crossed_motion
#print axioms grid_of_coupled_span
end

end RectangularH3.Boundary.Matching
