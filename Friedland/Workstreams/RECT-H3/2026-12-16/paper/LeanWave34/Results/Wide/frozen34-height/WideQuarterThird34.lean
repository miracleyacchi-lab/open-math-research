import WideHeight34
import WideLowBounds34

/-! Transposed low-rate cores with no lower bound on b beyond b≥a. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
variable {a b c p : ℕ}

theorem transposed_odd (H : Strict a b c) (ha : 13≤a) (hu : p≤47)
    (ho : p%2≠0) (he : 4*expected a b c=p*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hp,hl,hb⟩ := odd_anchor_width H ha ho he
  have hmod : p*c%4=0 := by rw [←he];omega
  rw [Nat.mul_mod] at hmod
  have hdiv : c%4=0 := by
    rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;> rw [h] at hmod <;> omega
  obtain ⟨n,hn⟩ := Nat.dvd_of_mod_eq_zero hdiv
  have hr : expected a b c=p*n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<4 by decide)
    rw [he,Nat.mul_left_comm 4 p,←hn]
  have hv : a*c*b≤(a+c-2+b)*expected a b c := by
    rw [Nat.mul_right_comm,show a+c-2+b=a+b+c-2 by omega]
    exact (ceiling_bounds H).2.2.1
  have hbc := H.ordered₂
  rw [hr,hn] at hv
  have h := upper_ratio (by omega : 0<n) (show 4*a-p+p=4*a by omega) hv
  apply Boundary.Matching.swap_last
  rw [hr,hn]
  exact anchor_grid ha hp hu ho hl hb (h.trans_eq (by
    rw [show a+4*n-2=a-2+4*n by omega];ring))

/-- All genuine denominator-four critical third-axis rates for
13≤a≤24, including every b from a onwards. -/
theorem exact_quarter_third (H : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hd : c∣4*expected a b c) (hn : ¬ c∣2*expected a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨p,he⟩ := hd
  rw [Nat.mul_comm c p] at he
  have hp := (anchor_width H ha he).2.1
  apply transposed_odd H ha (by omega) _ he
  intro hm
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero hm
  apply hn
  refine ⟨u,Nat.eq_of_mul_eq_mul_left (show 0<2 by decide) ?_⟩
  rw [hu] at he
  rw [←Nat.mul_assoc,show 2*2=4 by decide,he]
  ring

theorem all_quarter_third_wide (H : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hb : 65≤b) (hd : c∣4*expected a b c) :
    GridSpan a b c (expected a b c) := by
  by_cases h : c∣2*expected a b c
  · exact back_density H ha ha' hb (.inl rfl) h
  exact exact_quarter_third H ha ha' hd h

#print axioms transposed_odd
#print axioms exact_quarter_third
#print axioms all_quarter_third_wide
end RectangularH3.Wide29
