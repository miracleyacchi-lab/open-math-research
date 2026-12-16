import OddResidual

/-! The shared-donor shortfall is impossible in the whole quadratic
near-diagonal band, by critical arithmetic alone. -/
namespace RectangularH3.Four
open Gale

variable {a b c v : ℕ}

theorem odd_near_has_slack (h : Strict a b c) (hE : deficit a b c = L a b+2)
    (hv : b=a+2*v+1) (hnear : 2*v*v+v < a) :
    c ≤ (expected a b c-c)*(a+v-1) := by
  let m := a+v
  let r := expected a b c
  let d := r-c
  let P := v*v+v+1
  have ha := h.first
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hab : a+b=2*m+1 := by dsimp [m]; omega
  have hL : L a b=2*m-1 := by unfold L; omega
  have hN : a*b=r+(2*m+1) := by
    unfold deficit at hE
    change _-r = _ at hE
    omega
  have hN' : a*b+P=m*m+m+1 := by
    rw [hv]
    dsimp [m,P]
    ring
  have hmprod : m*(m-1)+m=m*m := by
    rw [Nat.mul_sub,Nat.mul_one]
    have hh := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    omega
  have hP : r+P=m*(m-1) := by omega
  have hnear' : 2*P < m+2 := by
    rw [Nat.mul_assoc] at hnear
    dsimp [P,m]
    omega
  have hform : (m-2)*(2*m+1)+m+2=2*(m*(m-1)) := by
    let t := m-2
    have hs : m=t+2 := by dsimp [t]; omega
    have ht : m-1=t+1 := by omega
    change t*(2*m+1)+m+2=_
    rw [ht,hs]
    ring
  have hlo : (m-2)*(2*m+1)<2*r := by
    have hh := congrArg (2*·) hP
    rw [Nat.mul_add] at hh
    omega
  obtain ⟨hcr,hcrit⟩ := odd_critical_budget h hE hab
  change c ≤ r at hcr
  change 2*c ≤ 2*(d*(m-1))+d at hcrit
  have hdr : c+d=r := Nat.add_sub_of_le hcr
  have hhi : 2*r≤d*(2*m+1) := by
    calc
      2*r=2*c+2*d := by rw [← hdr,Nat.mul_add]
      _≤(2*(d*(m-1))+d)+2*d := Nat.add_le_add_right hcrit _
      _=d*(2*m+1) := by
        let t := m-1
        have hs : m=t+1 := by dsimp [t]; omega
        change 2*(d*t)+d+2*d=_
        rw [hs]
        ring
  have hd : m-1 ≤ d := by
    by_contra! hn
    have he : d ≤ m-2 := by omega
    have hh := Nat.mul_le_mul_right (2*m+1) he
    omega
  have hrr : r ≤ d*m := by
    have hh := Nat.mul_le_mul_right m hd
    rw [Nat.mul_comm (m-1) m] at hh
    omega
  change c≤d*(m-1)
  have hh : d*(m-1)+d=d*m := by
    rw [Nat.mul_sub,Nat.mul_one]
    have hg := Nat.mul_le_mul_left d (show 1 ≤ m by omega)
    omega
  omega

theorem odd_near_grid (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b+2) (hv : b=a+2*v+1) (hnear : 2*v*v+v<a) :
    GridSpan a b c (expected a b c) := by
  apply odd_slack_grid h ha hE (m := a+v) (by omega)
  exact odd_near_has_slack h hE hv hnear

#print axioms odd_near_grid
end RectangularH3.Four
