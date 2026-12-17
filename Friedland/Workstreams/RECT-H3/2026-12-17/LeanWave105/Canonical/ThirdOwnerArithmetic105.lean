import Mathlib.Algebra.Order.Floor.Div

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Exact owner shortage test on the third gap; the extra two are necessary
because the ceiling uses a denominator strictly between c and 2c. -/
theorem third_literal_slots_iff105 {a b t : Nat} (ha : 4 ≤ a) (hab : a ≤ b) :
    (a*b*(a+b+1)) ⌈/⌉ (a+b+(a+b+1)-2) < (a+b+1)*t ↔
      a*b+2 ≤ t*(2*a+2*b-1) := by
  let c := a+b+1
  let D := 2*a+2*b-1
  let R := (a*b*c) ⌈/⌉ (a+b+c-2)
  have hc : 0<c := by dsimp [c]; omega
  have hD₂ : D < 2*c := by dsimp [D,c]; omega
  have hD₁ : c < D := by dsimp [D,c]; omega
  have hD : 0<D := by omega
  have hden : a+b+c-2=D := by dsimp [D,c]; omega
  have hR : R=(a*b*c) ⌈/⌉ D := by simp only [R,hden]
  change R<c*t ↔ a*b+2≤t*D
  constructor
  · intro h
    have hN : a*b*c ≤ D*R := (ceilDiv_le_iff_le_mul hD).mp hR.ge
    have hh := Nat.mul_le_mul_left D (show R+1≤c*t by omega)
    have hEq : D*(c*t)=(t*D)*c := by ac_rfl
    rw [Nat.mul_add, Nat.mul_one, hEq] at hh
    have hgap : (a*b)*c + D ≤ (t*D)*c := by omega
    by_contra! bad
    have hbad := Nat.mul_le_mul_right c (show t*D≤a*b+1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hbad
    omega
  · intro h
    have hh := Nat.mul_le_mul_right c h
    rw [Nat.add_mul] at hh
    have hEq : (t*D)*c=D*(c*t) := by ac_rfl
    rw [hEq] at hh
    have hpos : 0<c*t := by
      by_cases ht : t=0
      · simp [ht] at h
      · exact Nat.mul_pos hc (by omega)
    have hdec : c*t=(c*t-1)+1 := by omega
    conv at hh => rhs; rw [hdec, Nat.mul_add, Nat.mul_one]
    have hN : a*b*c ≤ D*(c*t-1) := by omega
    have hle : R≤c*t-1 := hR.le.trans ((ceilDiv_le_iff_le_mul hD).mpr hN)
    omega

/-- A nonnegative canonical layer with too few owner slots has a thin first
axis, and a quantitative width bound, for every t, without a rank scan. -/
theorem third_thin_of_product105 {a b t : Nat} (hab : a≤b)
    (h2 : 2*t<a) (hshort : a*b+2≤t*(2*a+2*b-1)) :
    2*t+1≤a ∧ a+1≤4*t ∧ (a-2*t)*b+2≤t*(2*a-1) ∧
      b+2≤4*t*t+t := by
  let d := a-2*t
  have hd : d+2*t=a := by dsimp [d]; omega
  have hd0 : 0<d := by omega
  have hD : 2*a+2*b-1=(2*a-1)+2*b := by omega
  rw [hD,Nat.mul_add] at hshort
  have heq : a*b=d*b+t*(2*b) := by
    rw [←hd, Nat.add_mul]
    ac_rfl
  have hmain : d*b+2≤t*(2*a-1) := by omega
  have hcoeff : 2*a-1<2*a := by omega
  have ht0 : 0<t := by
    by_contra! hh
    have hz : t=0 := by omega
    simp [hz] at hmain
  have hmain' : d*a < t*(2*a) :=
    ((Nat.mul_le_mul_left d hab).trans (by omega : d*b≤t*(2*a-1))).trans_lt
      (Nat.mul_lt_mul_of_pos_left hcoeff ht0)
  have hlt : d<2*t := Nat.lt_of_mul_lt_mul_right (by
    calc d*a < t*(2*a) := hmain'
         _ = (2*t)*a := by ac_rfl)
  have hdiff : 2*a-1=(4*t+1)+2*(d-1) := by omega
  have heq₂ : d*b=b+(d-1)*b := by
    conv => lhs; rw [show d=1+(d-1) by omega,Nat.add_mul,Nat.one_mul]
  rw [heq₂,hdiff,Nat.mul_add] at hmain
  have hmul : t*(2*(d-1)) ≤ (d-1)*b := calc
    _ = (d-1)*(2*t) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hfinal : t*(4*t+1)=4*t*t+t := by rw [Nat.mul_add,Nat.mul_one]; ac_rfl
  exact ⟨by omega, by omega, by
    rw [heq₂,hdiff,Nat.mul_add]
    exact hmain, by omega⟩

#print axioms third_literal_slots_iff105
#print axioms third_thin_of_product105

end RectangularH3.EarlyTransport46
