import WideOneAnchor35
import WidePencilLift35
import WideQuarterThird34

/-! Exact half-integral third-axis density with no restrictions beyond
the strict parameter domain. The first axis is not bounded. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c q w p y : ℕ}

theorem transposed_anchor (H : Strict a b c)
    (hq : 0<q) (hqa : q≤a) (hp : q≤p) (hD : q≤q*a-p) (hw : w≤b)
    (he : (q*a-p)*w=p*(a-2)+q*(p+y)) (g : NatRealized a q w p 0 y 0)
    (hd : q∣c) (hr : q*expected a b c=p*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n,hn⟩ := hd
  have h : expected a b c=p*n :=
    Nat.eq_of_mul_eq_mul_left hq (by rw [hr,Nat.mul_left_comm q p,←hn])
  have ha := H.first
  have hv : a*c*b≤(a+c-2+b)*expected a b c := by
    rw [Nat.mul_right_comm,show a+c-2+b=a+b+c-2 by omega]
    exact (ceiling_bounds H).2.2.1
  have hc := H.ordered₂
  have hn' : 0<n := by
    by_contra! hzero
    rw [show n=0 by omega,Nat.mul_zero] at hn
    omega
  apply Boundary.Matching.swap_last
  rw [h,hn] at hv ⊢
  exact one_anchor_volume (by omega) hq hqa hp hD hw hn' he g hv

/-- Every reduced denominator of at most two, without a cutoff on
any of the three original dimensions. -/
theorem half_third (H : Strict a b c) (hd : c∣2*expected a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨p,he⟩ := hd
  rw [Nat.mul_comm c p] at he
  by_cases hm : p%2=0
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hm
    apply integral_third H
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (show 0<2 by decide) ?_⟩
    rw [he,hk];ring
  obtain ⟨hl,hu⟩ := first_ratio_bounds H
  have h₀ := Nat.mul_lt_mul_of_pos_left hl (show 0<2 by decide)
  rw [he] at h₀ hu
  have hp : 3≤p := Nat.lt_of_mul_lt_mul_right h₀
  have hpa : p<a := Nat.lt_of_mul_lt_mul_right hu
  obtain ⟨w,y,hw,h,g⟩ := pencil_anchor hp hm hpa
  have hz : p*c%2=0 := by rw [←he,Nat.mul_mod_right]
  rw [Nat.mul_mod,show p%2=1 by omega] at hz
  have hc : 2∣c := Nat.dvd_of_mod_eq_zero (by omega)
  exact transposed_anchor H (by decide) (by omega) (by omega) (by omega)
    (hw.trans H.ordered₁) h g hc he

/-- All divisors of four for 13≤a≤24. No width threshold. -/
theorem quarter_third (H : Strict a b c) (ha : 13≤a) (ha' : a≤24)
    (hd : c∣4*expected a b c) : GridSpan a b c (expected a b c) := by
  by_cases hm : c∣2*expected a b c
  · exact half_third H hm
  exact exact_quarter_third H ha ha' hd hm

#print axioms transposed_anchor
#print axioms half_third
#print axioms quarter_third
end RectangularH3.Wide29
