import PlateauEndpoint
import PencilWideGate

/-! A witness at *any* selected member of the same critical plateau
projects to all its predecessors. This is not an assertion of monotonicity
of a budget, a rank list, or of the raw boundary of the plateaus. -/
namespace RectangularH3.SubmissionWave32
open ShortPencil

def Lift (W : ℕ → ℕ → ℕ → Prop) (a b c : ℕ) : Prop :=
  ∃ t, c ≤ t ∧ expected a b c = expected a b t ∧ W a b t

theorem lift_grid {W : ℕ → ℕ → ℕ → Prop}
    (h : ∀ a b c, W a b c → GridSpan a b c (expected a b c))
    (a b c : ℕ) (w : Lift W a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨t,ht,he,hw⟩ := w
  exact grid_on_smaller_critical_plateau ht he (complex_of_grid (h a b t hw))

/-- Only the finite interval from c to floor(rL/E) is needed, including
the right endpoint. No re-evaluation of expected at its members. -/
theorem lift_iff_interval {a b c : ℕ} (hs : Strict a b c) (W : ℕ → ℕ → ℕ → Prop) :
    Lift W a b c ↔
      ∃ t, c ≤ t ∧ t ≤ expected a b c * L a b / deficit a b c ∧ W a b t := by
  constructor
  · rintro ⟨t,ht,he,hw⟩
    have hu := (plateauTop_spec hs ht).2.2.2 t le_rfl he.symm
    exact ⟨t,ht,hu.trans (min_le_right _ _),hw⟩
  · rintro ⟨t,ht,hu,hw⟩
    have he := (plateauTop_spec hs ht).2.2.1
    unfold deficit at hu
    rw [plateauTop,min_eq_left hu] at he
    exact ⟨t,ht,he.symm,hw⟩

theorem lift_twice (W : ℕ → ℕ → ℕ → Prop) (a b c : ℕ) :
    Lift (Lift W) a b c ↔ Lift W a b c := by
  constructor
  · rintro ⟨t,ht,he,u,hu,hf,hw⟩
    exact ⟨u,ht.trans hu,he.trans hf,hw⟩
  · exact fun hw => ⟨c,le_rfl,rfl,hw⟩

/-- An internal predecessor: the pair criterion works at c=96,
neither at c=95 nor at the top c=97. No omission of the grid bound. -/
theorem internal_demo32 :
    ¬ Wide.Certified 13 14 95 ∧ Wide.Certified 13 14 96 ∧
    ¬ Wide.Certified 13 14 97 ∧ expected 13 14 97 = 145 ∧
    expected 13 14 98 = 146 ∧ GridSpan 13 14 95 145 := by
  have hp : Wide.Certified 13 14 96 := by decide +kernel
  refine ⟨by decide +kernel,hp,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have hh : Lift Wide.Certified 13 14 95 :=
    ⟨96,by decide,by decide +kernel,hp⟩
  exact lift_grid (fun _ _ _ hg => Wide.certified_grid hg) 13 14 95 hh

#print axioms internal_demo32
#print axioms lift_iff_interval
#print axioms lift_twice
#print axioms lift_grid
end RectangularH3.SubmissionWave32
