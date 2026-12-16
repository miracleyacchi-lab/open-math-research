import OddTailGate21
import PlateauActiveRoute

namespace RectangularH3.SubmissionWave21

def OddActiveCovered (a b u : ℕ) : Prop :=
  let v := activeStart a b u
  ShortPencil.Wide.OddCertified a v (v+u)

theorem grid_of_active_odd {a b u : ℕ} (ha : 4≤a) (hb : a≤b)
    (hu : 0<u) (hg : u+2<a) (h : OddActiveCovered a b u) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  apply grid_of_active_seed ha hb hu hg
  exact ShortPencil.Wide.odd_certified_grid h

#print axioms grid_of_active_odd
end RectangularH3.SubmissionWave21
