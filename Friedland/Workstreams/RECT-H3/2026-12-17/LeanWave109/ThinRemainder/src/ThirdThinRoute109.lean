import ThirdThinRemainder109
import ThirdUnified109

/-! Thread the genuinely available matching witnesses into the already
unified third-gap tree. No negative-callback proof or analytic geometry
is replayed by this adapter. -/
namespace RectangularH3.EarlyTransport46

def ThirdThinBeyondMatching109 (a b s : ℕ) : Prop :=
  ThirdThinLeft109 a b s ∧ thirdSurplus109 a b < leftoverOwners109 a b*(a+b-2)

theorem third_gap_after_thin_matching109 {a b : ℕ} (ha : 4≤a) (hab : a≤b)
    (thin : ∀ s, ThirdThinBeyondMatching109 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (neg : ∀ s, ThirdNegativeLeft109 a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  apply third_gap_after_unified109 ha hab ?_ neg
  intro s h
  by_cases hp : leftoverOwners109 a b*(a+b-2) ≤ thirdSurplus109 a b
  · exact third_gap_thin_remainder_grid109 h.1 hp
  · exact thin s ⟨h,Nat.lt_of_not_ge hp⟩

/-- If the largest uniform owner count fails, every smaller count fails
the matching budget. A larger count violates the slot inequality. -/
theorem no_uniform_owner_beyond_matching109 {a b s u : ℕ}
    (h : ThirdThinBeyondMatching109 a b s)
    (hfit : (a+b+1)*u≤expected a b (a+b+1)) :
    u*(a+b-2)<a*b-expected a b (a+b+1) := by
  have ha : 4≤a := by have := h.1.1.1.1; omega
  have hab : a≤b := h.1.1.1.2.1
  have hb : 0<nextGap109 a b := by dsimp only [nextGap109]; omega
  have hlo : u≤smallerOwners109 a b := (Nat.le_div_iff_mul_le hb).mpr (by
    rw [Nat.mul_comm]; exact hfit)
  by_contra! hh
  have hev := (third_remainder_fits_iff109 ha hab).mp
    (hh.trans (Nat.mul_le_mul_right (a+b-2) hlo))
  exact (Nat.not_lt_of_ge hev h.2)

theorem third_thin_wide_not_analytic109 {a b s : ℕ}
    (h : ThirdThin107 a b s) (hwide : 3*s≤a) : b+2≤2*a := by
  have hp := h.2.2.2.2.2.2.1
  have hs : 0<s := by have := h.2.1; omega
  have hx := Nat.mul_le_mul_right b (show s≤a-2*s by omega)
  have h₂ : s*b<s*(2*a-1) := by omega
  have h₃ := Nat.lt_of_mul_lt_mul_left h₂
  omega

#print axioms third_gap_after_thin_matching109
#print axioms no_uniform_owner_beyond_matching109
#print axioms third_thin_wide_not_analytic109
end RectangularH3.EarlyTransport46
