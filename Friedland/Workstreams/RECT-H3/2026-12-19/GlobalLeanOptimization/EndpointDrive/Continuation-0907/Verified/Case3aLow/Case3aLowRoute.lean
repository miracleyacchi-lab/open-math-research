import Case3aScope0848

namespace RectangularH3.Backwards107

theorem case3a_small_rainbow_area {a b c d : ℕ}
    (ha : 13 ≤ a) (hdlo : 7 ≤ d) (hdhi : d ≤ 9)
    (hf : deficit a b c = L a b + d)
    (hh : 2 * deficit a b c ≤ 3 * b) :
    2 * (L a b + d) + Nat.choose d (d / 2) ≤ a*b + 1 := by
  have hwidth := (case3a_low_half_width0848 (by omega : 2 ≤ a) hf).mp hh
  have hprod := Nat.mul_le_mul_right b ha
  have hcost : Nat.choose d (d / 2) ≤ 126 := by
    rcases (show d = 7 ∨ d = 8 ∨ d = 9 by omega) with rfl | rfl | rfl <;> decide
  omega

theorem case3a_rainbow_small_width {a b c d : ℕ}
    (ha : 13 ≤ a) (hdlo : 7 ≤ d) (hdhi : d ≤ 8)
    (hf : deficit a b c = L a b + d)
    (hh : 2 * deficit a b c ≤ 3 * b) :
    d * max 3 (d-2) ≤ L a b := by
  have hwidth := (case3a_low_half_width0848 (by omega : 2 ≤ a) hf).mp hh
  unfold L
  rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl <;> norm_num <;> omega

theorem case3a_nine_rainbow_or_small {a b c : ℕ}
    (ha : 13 ≤ a) (hf : deficit a b c = L a b + 9)
    (hh : 2 * deficit a b c ≤ 3 * b) :
    63 ≤ L a b ∨
      L a b = 51 ∨ (54 ≤ L a b ∧ L a b ≤ 61) ∨
      (a = 13 ∧ (b = 41 ∨ b = 42 ∨ b = 51)) ∨
      (a = 14 ∧ b = 50) ∨ (a = 15 ∧ b = 49) ∨ (a = 16 ∧ b = 48) := by
  have hwidth := (case3a_low_half_width0848 (by omega : 2 ≤ a) hf).mp hh
  unfold L
  omega

theorem case3a_from_fixed_rank_endpoint {a b c u r : ℕ}
    (hc : c ≤ u) (hr : expected a b c = r) (hw : GridSpan a b u r) :
    GridSpan a b c (expected a b c) := by
  rw [hr]
  obtain ⟨x,y,z,hxyz⟩ := hw
  have hSpan : ComplexSpan a b u r :=
    ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
      fun t k => ((z t k).val : ℂ), hxyz⟩
  exact grid_of_complex (span_project_last hc hSpan)

#print axioms case3a_small_rainbow_area
#print axioms case3a_rainbow_small_width
#print axioms case3a_nine_rainbow_or_small
#print axioms case3a_from_fixed_rank_endpoint

end RectangularH3.Backwards107
