import WideLowRates36
import WideHighRates36
import WideReducedRate36
import WideRampFinal35

/-! Canonical denominator interface. In particular all Wide branches
may now use the same test on the actual critical rank, with no trial of
a rational approximation. None of these tests is asserted necessary. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
variable {a b c q s : ℕ}

/-- Every reduced rate with a single pair of explicit height and
width gates. The high branch also works under the cheaper q·s+2 gate. -/
theorem sharp_rate (H : Strict a b c) (hq : 0<q) (hs : 1≤s)
    (hcop : Nat.Coprime q s) (ha : (q+1)*s+2≤a) (hb : (q+1)*(q+1)≤b)
    (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  by_cases h : s+2≤q
  · exact low_rates H hs h hcop ha
      ((Nat.mul_le_mul_left _ (show q-s≤q+1 by omega)).trans hb) hr
  by_cases h₀ : q=s+1
  · exact almost_two H hs h₀ ha hb hr
  rw [Nat.add_mul,Nat.one_mul] at ha
  by_cases h₁ : 4≤q
  · exact high_rates H h₁ (by omega) hcop (by omega) hr
  rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl
  · rw [Nat.one_mul,Nat.mul_comm (1+s) c] at hr
    exact integral_third H ⟨1+s,hr⟩
  · exact half_third H ⟨2+s,by rw [hr,Nat.mul_comm]⟩
  · exact all_thirds H (by omega) ⟨3+s,by rw [hr,Nat.mul_comm]⟩

theorem canonical_cutoff (H : Strict a b c)
    (ha : (rateDen a b c+1)*rateExcess a b c+2≤a)
    (hb : (rateDen a b c+1)*(rateDen a b c+1)≤b) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hq,hs,hcop,_,hr⟩ := reduced_rate H
  exact sharp_rate H hq hs hcop ha hb hr

/-- For a true wide shape the density criterion is a semigroup test
on a−2 and a possible low-rate width gate. The trial indices e,k
may both be bounded by a because s and q are positive. -/
def rateWindow (a b q s : ℕ) : Prop :=
  q≤4 ∨ ∃ e k : ℕ, 1≤e ∧ a=e*s+2+q*k ∧
    (q≤s ∨ 2≤e ∧ e*(if q=s+1 then q+1 else q-s)≤b)

theorem window_grid (H : Strict a b c) (ha : 13≤a) (hb : 2*a≤b)
    (h : rateWindow a b (rateDen a b c) (rateExcess a b c)) :
    GridSpan a b c (expected a b c) := by
  let q := rateDen a b c
  let s := rateExcess a b c
  obtain ⟨hq,hs,_,hc,hr⟩ := reduced_rate H
  change 0<q at hq
  change 1≤s at hs
  change q∣c at hc
  change q*expected a b c=(q+s)*c at hr
  change rateWindow a b q s at h
  by_cases hq' : q≤4
  · have hd : q∣3 ∨ q∣4 := by
      rcases (show q=1 ∨ q=2 ∨ q=3 ∨ q=4 by omega) with h₀|h₀|h₀|h₀ <;>
        rw [h₀] <;> decide
    exact unbounded_through_four H ha
      (hd.imp (rate_dvd H).mpr (rate_dvd H).mpr)
  unfold rateWindow at h
  obtain ⟨e,k,he,hk,hg⟩ := h.resolve_left hq'
  have he' := Nat.le_mul_of_pos_left s he
  by_cases hm : q≤s
  · exact high_progression H (by omega) hm he hk (by omega) hc hr
  obtain ⟨he₂,hw⟩ := hg.resolve_left hm
  by_cases h₀ : q=s+1
  · rw [if_pos h₀] at hw
    exact almost_two_progression H hs he₂ h₀ hk hw hc hr
  rw [if_neg h₀] at hw
  have h₁ := Nat.mul_le_mul_right (q-s) he₂
  have h₂ := Nat.mul_le_mul_right s he₂
  exact low_progression H hs he₂ (by omega) hk hw (by omega) hc hr

/-- Common conclusion in the exact type used by the smallWide and
outer fields. This is only the part meeting rateWindow, not an
inhabitant of either unrestricted field. -/
theorem wide_span (H : Strict a b c) (ha : 13≤a)
    (hb : (a≤24 ∧ 65≤b) ∨ 400*a≤b)
    (h : rateWindow a b (rateDen a b c) (rateExcess a b c)) :
    SpanAt a b c :=
  complex_of_grid (window_grid H ha (by omega) h)

#print axioms sharp_rate
#print axioms canonical_cutoff
#print axioms window_grid
#print axioms wide_span
end RectangularH3.Wide29
