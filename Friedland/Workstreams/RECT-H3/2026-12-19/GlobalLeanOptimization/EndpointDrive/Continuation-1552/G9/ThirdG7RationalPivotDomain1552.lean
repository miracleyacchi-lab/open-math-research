import Mathlib.RingTheory.Localization.Away.Basic

namespace RectangularH3.ThirdG9
variable {R : Type*} [CommRing R]

/-- If a next pivot is already rational in the older chart, invert its
actual numerator, preserving the original denominator. No extra chart
coordinate is introduced. -/
theorem g7_rational_pivot_open (d : R) (x : Localization.Away d) (hx : x ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ IsUnit
      ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d * a)) d a) x) := by
  obtain ⟨⟨a,b⟩, h⟩ := IsLocalization.surj (Submonoid.powers d) x
  have hden := IsLocalization.map_units (Localization.Away d) b
  have ha : a ≠ 0 := by
    intro haz
    apply hx
    have hzero : x * algebraMap R (Localization.Away d) b = 0 := by
      simpa [haz] using h
    exact (hden.mul_left_inj).mp (hzero.trans (zero_mul _).symm)
  refine ⟨a,ha,?_⟩
  let g : Localization.Away d →+* Localization.Away (d*a) :=
    IsLocalization.Away.awayToAwayRight d a
  have hg (s : R) : g (algebraMap R (Localization.Away d) s) =
      algebraMap R (Localization.Away (d*a)) s :=
    IsLocalization.Away.awayToAwayRight_eq d a s
  have h' := congrArg g h
  rw [map_mul, hg, hg] at h'
  have hu : IsUnit (algebraMap R (Localization.Away (d*a)) a) :=
    IsLocalization.Away.isUnit_of_dvd (d*a) (dvd_mul_left a d)
  exact (Commute.all _ _).isUnit_mul_iff.mp (h'.symm ▸ hu) |>.1

#print axioms g7_rational_pivot_open
end RectangularH3.ThirdG9
