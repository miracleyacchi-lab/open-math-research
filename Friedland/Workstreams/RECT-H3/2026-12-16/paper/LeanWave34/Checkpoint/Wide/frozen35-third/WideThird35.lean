import WideThirdRows35
import WideThirdWidth35
import WideHalfThird35

/-! Exact denominator three and the complete low-rate join. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c p : ℕ}

theorem ternary_anchor (ha : 13≤a) (hp : 4≤p) (hu : p≤35) (ho : p%3≠0)
    (hl : 2*p<3*a) :
    ∃ w y : ℕ, 3*w≤2*p+10 ∧ (3*a-p)*w=p*(a-2)+3*(p+y) ∧
      NatRealized a 3 w p 0 y 0 := by
  obtain ⟨i,w,y,h,g⟩ := Third35.supplies hp hu ho (Nat.mod_lt a (by decide : 0<3))
  obtain ⟨hi,hr,ht,hw,hb,hp',he,hf⟩ := h
  have hle : i≤a := by omega
  obtain ⟨k,hk⟩ : ∃ k : ℕ, a=i+3*k := ⟨(a-i)/3,by omega⟩
  let D := w*3-p
  have hd : D+p=w*3 := by unfold D;omega
  have hD : 3≤D := by unfold D;omega
  have G := raise_height (by decide : 0<3) hw (by omega) hd hD
    (route_sound small_realized g) k
  have J := lifted_cost hi hf hd he k
  rw [←hk] at G J
  exact ⟨w,y+D*k,hb,J,G⟩

theorem transposed_three (H : Strict a b c) (ha : 13≤a) (hu : p≤35)
    (he : 3*expected a b c=p*c) : GridSpan a b c (expected a b c) := by
  by_cases hm : p%3=0
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hm
    apply integral_third H
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (show 0<3 by decide) ?_⟩
    rw [he,hk];ring
  obtain ⟨hp,hl,hb⟩ := third_width H ha he
  obtain ⟨w,y,hw,h,g⟩ := ternary_anchor ha hp hu hm hl
  have hz : p*c%3=0 := by rw [←he,Nat.mul_mod_right]
  rw [Nat.mul_mod] at hz
  have hc : 3∣c := by
    apply Nat.dvd_of_mod_eq_zero
    rcases (show p%3=1 ∨ p%3=2 by omega) with r|r <;> rw [r] at hz <;> omega
  exact transposed_anchor H (by decide) (by omega) (by omega) (by omega)
    (by omega) h g hc he

theorem ternary_third (H : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hd : c∣3*expected a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨p,he⟩ := hd
  rw [Nat.mul_comm c p] at he
  have hp := (third_width H ha he).2.1
  exact transposed_three H ha (by omega) he

/-- Strict H3, any b≥a and 13≤a≤24, all third-axis denominators ≤4. -/
theorem third_through_four (H : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hd : c∣3*expected a b c ∨ c∣4*expected a b c) :
    GridSpan a b c (expected a b c) := by
  rcases hd with h|h
  · exact ternary_third H ha ha' h
  exact quarter_third H ha ha' h

#print axioms ternary_anchor
#print axioms transposed_three
#print axioms ternary_third
#print axioms third_through_four
end RectangularH3.Wide29
