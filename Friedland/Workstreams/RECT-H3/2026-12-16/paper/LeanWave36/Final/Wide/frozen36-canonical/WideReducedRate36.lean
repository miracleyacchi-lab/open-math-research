import WideBackFinal30

/-! Canonical reduced density of the actual critical rank. No user
or solver choice of a denominator is needed at the field interface. -/
namespace RectangularH3.Wide29
variable {a b c r : ℕ}

def rateDen (a b c : ℕ) : ℕ := c/Nat.gcd c (expected a b c)
def rateExcess (a b c : ℕ) : ℕ :=
  (expected a b c-c)/Nat.gcd c (expected a b c)

theorem reduced_rate (H : Strict a b c) :
    0<rateDen a b c ∧ 1≤rateExcess a b c ∧
    Nat.Coprime (rateDen a b c) (rateExcess a b c) ∧ rateDen a b c∣c ∧
    rateDen a b c*expected a b c=(rateDen a b c+rateExcess a b c)*c := by
  let R := expected a b c
  let g := Nat.gcd c R
  let q := c/g
  let p := R/g
  have hc : 0<c := Nat.zero_lt_of_lt H.ordered₂
  have hg : 0<g := Nat.gcd_pos_of_pos_left R hc
  have hq : g*q=c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c R)
  have hp : g*p=R := Nat.mul_div_cancel' (Nat.gcd_dvd_right c R)
  have hqp : q<p := Nat.lt_of_mul_lt_mul_left (a:=g)
    (by rw [hq,hp];exact (first_ratio_bounds H).1)
  have hσ : rateExcess a b c=p-q := by
    have he : g*(p-q)=R-c := by rw [Nat.mul_sub,hp,hq]
    change (R-c)/g=p-q
    rw [←he,Nat.mul_div_cancel_left _ hg]
  have hcop : Nat.Coprime q p := Nat.coprime_div_gcd_div_gcd hg
  rw [hσ]
  change 0<q ∧ 1≤p-q ∧ Nat.Coprime q (p-q) ∧ q∣c ∧ q*R=(q+(p-q))*c
  refine ⟨?_,by omega,?_,⟨g,by rw [Nat.mul_comm,hq]⟩,?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left c R)) hg
  · apply Nat.coprime_self_add_right.mp
    rwa [Nat.add_sub_of_le hqp.le]
  · rw [Nat.add_sub_of_le hqp.le]
    calc
      _ = q*(g*p) := by rw [hp]
      _ = p*(g*q) := by ring
      _ = _ := by rw [hq]

theorem rate_dvd (H : Strict a b c) :
    c∣r*expected a b c ↔ rateDen a b c∣r := by
  obtain ⟨_,_,hcop,_,hr⟩ := reduced_rate H
  let q := rateDen a b c
  let s := rateExcess a b c
  change q*expected a b c=(q+s)*c at hr
  change Nat.Coprime q s at hcop
  change c∣r*expected a b c ↔ q∣r
  have hc := Nat.zero_lt_of_lt H.ordered₂
  constructor
  · rintro ⟨u,hu⟩
    have he : q*u=r*(q+s) := by
      apply Nat.eq_of_mul_eq_mul_left hc
      calc
        _ = q*(c*u) := by ring
        _ = r*(q*expected a b c) := by rw [←hu];ring
        _ = _ := by rw [hr];ring
    exact (Nat.coprime_self_add_right.mpr hcop).dvd_of_dvd_mul_right ⟨u,he.symm⟩
  · rintro ⟨u,hu⟩
    refine ⟨(q+s)*u,?_⟩
    rw [hu,Nat.mul_right_comm,hr]
    ring

#print axioms reduced_rate
#print axioms rate_dvd
end RectangularH3.Wide29
