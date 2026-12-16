import FourOwnerConcrete

namespace RectangularH3.FourOwner
open scoped Nat

def oddDemand (a m h u v : ℤ) : ℤ :=
  (m+1-v)*(a-u-v)-((a-2)*m+h-u-v)

theorem low_after_high (a m h : ℤ) :
    oddDemand a m h 1 0 = m+(a-h) := by unfold oddDemand; ring

theorem high_after_low (a m h : ℤ) :
    oddDemand a m h 0 1 = m-h+1 := by unfold oddDemand; ring

theorem high_after_high (a m h : ℤ) :
    oddDemand a m h 1 1 = 2-h := by unfold oddDemand; ring

structure OddFirstPlan (a m h l : ℤ) : Prop where
  first_low_supply : m+l = oddDemand a m h 1 0
  first_low_labels : l+1≤m
  ordinary_high_demand : max 0 (oddDemand a m h 0 1)=max 0 (m-h+1)
  consecutive_high_demand : max 0 (oddDemand a m h 1 1)=0
  first_sender_one_waste : m+1-m=1
  second_sender_two_waste : l + max 0 (m-h+1) + 2 ≤ m+1
  repeated_color : 2≤m
  low_nonempty : 1≤l
  room_for_three_high : 3*l≤h

/-- For the only negative-D regime, each low is followed by three high
owners; the first and second senders leave the prescribed waste. This
is the numerical plan, not the geometric realization of a color. -/
theorem odd_first_plan {a m h l : ℤ} (hal : a=h+l) (hl : 1≤l)
    (hH : 3*l≤h) (ham : a≤2*m+1) (hm : 4≤m) :
    OddFirstPlan a m h l := by
  have hlm : l+1≤m := by omega
  refine ⟨by rw [low_after_high]; omega,hlm,by rw [high_after_low],
    by rw [high_after_high,max_eq_left]; omega,by ring,?_,by omega,hl,hH⟩
  by_cases hp : 0≤m-h+1
  · rw [max_eq_right hp]
    omega
  · rw [max_eq_left (by omega : m-h+1≤0)]
    omega

structure OddFirstCounts (a b c r : ℕ) : Prop where
  geometry : c=L a b+1
  exact : r=expected a b c
  lower : 8≤b
  plan :
    let m : ℤ := b/2
    let l : ℤ := (a/4 : ℕ)
    let h := (a:ℤ)-l
    (b:ℤ)=2*m+1 ∧ (c:ℤ)=2*m+a ∧ (r:ℤ)=a*m+h ∧ OddFirstPlan a m h l

theorem odd_first_counts {a b c : ℕ} (hs : Strict a b c) (hc : c=L a b+1)
    (hb : b%2=1) (hw : (a-1)*(2*a-4+1)<2*b) :
    OddFirstCounts a b c (expected a b c) := by
  have ha := hs.first
  have hab := hs.ordered₁
  have hw' : (a*1-1)*(2*a-4+1)<2*b := by simpa using hw
  have hb8 : 8≤b := by
    rcases sufficient_width ha (by decide : 0<(1:ℕ)) hw' with hh|hh <;> omega
  refine ⟨hc,rfl,hb8,?_⟩
  let m : ℕ := b/2
  let l : ℕ := a/4
  let h : ℕ := a-l
  have hblow : fourLow b 1=m := by unfold fourLow m; omega
  have hbrem : fourRem b 1=3 := by unfold fourRem; omega
  have hhigh : fourHigh a b 1=h := by
    unfold fourHigh h l
    rw [hbrem,Nat.ceilDiv_eq_add_pred_div]
    omega
  have hR : expected a b c=a*m+h := by rw [counts_exact hs hc (by decide) hw',hblow,hhigh]
  have hz : b=2*m+1 := by unfold m; omega
  have hc' : c=2*m+a := by unfold L at hc; omega
  have hl : 1≤l := by unfold l; omega
  have hh : 3*l≤h := by unfold h l; omega
  have hm : 4≤m := by unfold m; omega
  have hl' : (l:ℤ)≤a := by unfold l; omega
  have hcast : (h:ℤ)=(a:ℤ)-l := by unfold h; omega
  change (b:ℤ)=2*(m:ℤ)+1 ∧ (c:ℤ)=2*(m:ℤ)+a ∧
    (expected a b c:ℤ)=a*(m:ℤ)+((a:ℤ)-l) ∧
    OddFirstPlan a m ((a:ℤ)-l) l
  have hé : (expected a b c:ℤ)=(a:ℤ)*m+h := by exact_mod_cast hR
  refine ⟨by exact_mod_cast hz,by exact_mod_cast hc',by rw [← hcast,hé],?_⟩
  apply odd_first_plan (by ring) (by omega) ?_ (by omega) (by omega)
  rw [← hcast]
  exact_mod_cast hh

#print axioms odd_first_plan
#print axioms odd_first_counts
end RectangularH3.FourOwner
