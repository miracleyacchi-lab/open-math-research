import WideRampLift35
import WideRampRows35
import WideRampRoom35
import WideThird35

/-! Uniform third-axis denominators 1–4, with no aspect or lower
width condition and no upper bound on the first axis. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c p : ℕ}

theorem ramp_three (hp : 25≤p) (ho : p%3≠0)
    (hl : 2*p<3*a) (hb : 3*p≤3*b+3) :
    ∃ w y : ℕ, w≤b ∧ (3*a-p)*w=p*(a-2)+3*(p+y) ∧
      NatRealized a 3 w p 0 y 0 := by
  let r := 25+(p-25)%9
  let k := (p-25)/9
  have e : Elbow 3 := route_sound small_realized RampData.elbow3
  have g := RampData.entry3 (p:=r) (by unfold r;omega) (by unfold r;omega)
    (by unfold r;omega) (Nat.mod_lt a (by decide : 0<3))
  exact ramp_anchor (.inl rfl) (by omega) hl hb
    (show p=r+3*3*k by unfold k r;omega) e g

theorem ramp_four (hp : 31≤p) (ho : p%2≠0)
    (hl : p<2*a) (hb : 3*p≤4*b+3) :
    ∃ w y : ℕ, w≤b ∧ (4*a-p)*w=p*(a-2)+4*(p+y) ∧
      NatRealized a 4 w p 0 y 0 := by
  let r := 31+(p-31)%16
  let k := (p-31)/16
  have e : Elbow 4 := route_sound small_realized RampData.elbow4
  have g := RampData.entry4 (p:=r) (by unfold r;omega) (by unfold r;omega)
    (by unfold r;omega) (Nat.mod_lt a (by decide : 0<4))
  exact ramp_anchor (.inr rfl) (by omega) (by omega) hb
    (show p=r+4*4*k by unfold k r;omega) e g

/-- The low numerators use the 66 height anchors. Larger ones use
18 diagonal ramps, one for each reduced residue and height class. -/
theorem all_thirds (H : Strict a b c) (ha : 13≤a)
    (hd : c∣3*expected a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨p,he⟩ := hd
  rw [Nat.mul_comm c p] at he
  by_cases hs : p≤35
  · exact transposed_three H ha hs he
  by_cases hm : p%3=0
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hm
    apply integral_third H
    refine ⟨k,Nat.eq_of_mul_eq_mul_left (show 0<3 by decide) ?_⟩
    rw [he,hk];ring
  have hl := (third_width H ha he).2.1
  have hb := ramp_room H (by omega) (by decide) (by decide) he
  obtain ⟨w,y,hw,h,g⟩ := ramp_three (by omega) hm hl hb
  have hz : p*c%3=0 := by rw [←he,Nat.mul_mod_right]
  rw [Nat.mul_mod] at hz
  have hc : 3∣c := by
    apply Nat.dvd_of_mod_eq_zero
    rcases (show p%3=1 ∨ p%3=2 by omega) with r|r <;> rw [r] at hz <;> omega
  exact transposed_anchor H (by decide) (by omega) (by omega) (by omega)
    hw h g hc he

/-- The 32 diagonal quarter ramps remove the upper bound on p.
Even numerators use the analytic pencil theorem. -/
theorem all_quarters (H : Strict a b c) (ha : 13≤a)
    (hd : c∣4*expected a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨p,he⟩ := hd
  rw [Nat.mul_comm c p] at he
  by_cases hm : p%2=0
  · obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero hm
    apply half_third H
    refine ⟨u,Nat.eq_of_mul_eq_mul_left (show 0<2 by decide) ?_⟩
    rw [hu] at he
    rw [←Nat.mul_assoc,show 2*2=4 by decide,he]
    ring
  by_cases hs : p≤47
  · exact transposed_odd H ha hs hm he
  have hl := (anchor_width H ha he).2.1
  have hb := ramp_room H (by omega) (by decide) (by decide) he
  obtain ⟨w,y,hw,h,g⟩ := ramp_four (by omega) hm hl hb
  have hz : p*c%4=0 := by rw [←he,Nat.mul_mod_right]
  rw [Nat.mul_mod] at hz
  have hc : 4∣c := by
    apply Nat.dvd_of_mod_eq_zero
    rcases (show p%4=1 ∨ p%4=3 by omega) with r|r <;> rw [r] at hz <;> omega
  exact transposed_anchor H (by decide) (by omega) (by omega) (by omega)
    hw h g hc he

theorem unbounded_through_four (H : Strict a b c) (ha : 13≤a)
    (hd : c∣3*expected a b c ∨ c∣4*expected a b c) :
    GridSpan a b c (expected a b c) := by
  rcases hd with h|h
  · exact all_thirds H ha h
  exact all_quarters H ha h

#print axioms ramp_three
#print axioms ramp_four
#print axioms all_thirds
#print axioms all_quarters
#print axioms unbounded_through_four
end RectangularH3.Wide29
