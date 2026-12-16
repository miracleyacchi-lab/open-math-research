import WideQuarter34
import WideFinal29

/-! Complete critical denominator four, with all widths b≥65. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
variable {a b c : ℕ}

theorem wide_four (h : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hv : 65≤b) (hc : L a b<c) (hd : 3*b<deficit a b c)
    (hr : b ∣ 4*expected a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨p,he⟩ := hr
  rw [Nat.mul_comm b p] at he
  by_cases hp : p%2=0
  · obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero hp
    apply middle_density h ha ha' hv hc hd (.inl rfl)
    refine ⟨u,Nat.eq_of_mul_eq_mul_left (show 0<2 by decide) ?_⟩
    rw [hu] at he
    rw [←Nat.mul_assoc,show 2*2=4 by decide,he]
    ring
  obtain ⟨hl,hu⟩ := middle_bounds h hc hd (by decide) he
  apply Q4.quarter_ratio ha ha' hl hu hp hv he
  rw [show a+b-2+c=a+b+c-2 by omega]
  exact (ceiling_bounds h).2.2.1

theorem wide_through_four (h : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hv : 65≤b) (hc : L a b<c) (hd : 3*b<deficit a b c)
    (hr : b ∣ 4*expected a b c ∨ b ∣ 3*expected a b c) : SpanAt a b c := by
  apply complex_of_grid
  rcases hr with h₄|h₃
  · exact wide_four h ha ha' hv hc hd h₄
  · exact middle_density h ha ha' hv hc hd (.inr rfl) h₃

#print axioms wide_four
#print axioms wide_through_four
end RectangularH3.Wide29
