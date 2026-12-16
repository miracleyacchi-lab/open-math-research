import WideDensity29
import WideRegistry29
import MidSpareCritical

/-! Two entire infinite branches in the wide middle range. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare

variable {a b c q p : ℕ}

theorem middle_bounds (h : Strict a b c) (hc : L a b < c)
    (hd : 3*b < deficit a b c) (hq : 0<q) (he : q*expected a b c=p*b) :
    q*a<2*p ∧ p+3*q<q*a := by
  have ha := h.first
  have hab := h.ordered₁
  have hb := h.ordered₂
  obtain ⟨hcr,_,hu,_⟩ := ceiling_bounds h
  have hS : a+b+c-2<2*c := by unfold L at hc; omega
  have h₂ : a*b<2*expected a b c := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c)
    exact hu.trans_lt ((Nat.mul_lt_mul_of_pos_right hS (by omega)).trans_eq (by ring))
  unfold deficit at hd
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=b)
    calc
      _ = q*(a*b) := by ring
      _ < q*(2*expected a b c) := Nat.mul_lt_mul_of_pos_left h₂ hq
      _ = 2*p*b := by rw [Nat.mul_left_comm,he]; ring
  · apply Nat.lt_of_mul_lt_mul_right (a:=b)
    calc
      _ = q*(expected a b c+3*b) := by rw [Nat.mul_add,he]; ring
      _ < q*(a*b) := Nat.mul_lt_mul_of_pos_left (by omega) hq
      _ = _ := by ring

theorem integral_middle (h : Strict a b c) (he : b ∣ expected a b c) :
    GridSpan a b c (expected a b c) := by
  apply grid_slice h
  right
  unfold Slice
  have ha := h.first
  have hab := h.ordered₁
  obtain ⟨_,_,hu,_⟩ := ceiling_bounds h
  apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega)
  calc
    _ = a*b*c := by ring
    _ ≤ _ := hu
    _ = b*(expected a b c + expected a b c/b * L a c) := by
      rw [show a+b+c-2=b+L a c by unfold L; omega,Nat.add_mul,
        Nat.mul_add b,←Nat.mul_assoc b (expected a b c/b), Nat.mul_div_cancel' he,
        Nat.mul_comm (L a c)]

theorem middle_density (h : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hv : 65≤b) (hc : L a b < c) (hd : 3*b < deficit a b c)
    (hq : q=2 ∨ q=3) (he : b ∣ q*expected a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨p,he⟩ := he
  rw [Nat.mul_comm b p] at he
  obtain ⟨hl,hu⟩ := middle_bounds h hc hd (by omega) he
  by_cases hp : p%q=0
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hp
    apply integral_middle h
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (show 0<q by omega) ?_⟩
    rw [he,hk]
    ring
  rcases hq with rfl|rfl
  · exact exact_half h (hit_record rows2 ha ha' hl hu hp) hv
      (by omega) (by omega) (by omega) he
  · exact exact_third h (hit_record rows3 ha ha' hl hu hp) hv
      (by omega) (by omega) hp he

/-- For every width b≥65 and strict third axis in the post-diagonal,
non-small-deficit region, dispose of all rank densities with reduced
denominator at most three, including perfect-budget cases. -/
theorem wide_small_denominator (h : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hv : 65≤b) (hc : L a b<c) (hd : 3*b<deficit a b c)
    (hr : b ∣ 2*expected a b c ∨ b ∣ 3*expected a b c) : SpanAt a b c := by
  apply complex_of_grid
  rcases hr with h₂|h₃
  · exact middle_density h ha ha' hv hc hd (.inl rfl) h₂
  · exact middle_density h ha ha' hv hc hd (.inr rfl) h₃

#print axioms middle_bounds
#print axioms integral_middle
#print axioms middle_density
#print axioms wide_small_denominator
end RectangularH3.Wide29
