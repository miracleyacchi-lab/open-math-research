import ThirdOwnerArithmetic105

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- The shortfall is an exact quotient, not merely a bound. Natural
subtraction makes the formula valid even when all slots already fit. -/
theorem third_owner_shortfall105 {a b t : Nat} (ha : 4≤a) (hab : a≤b) :
    (a+b+1)*t - ((a*b*(a+b+1)) ⌈/⌉ (a+b+(a+b+1)-2)) =
      (a+b+1)*(t*(2*a+2*b-1)-a*b)/(2*a+2*b-1) := by
  let c := a+b+1
  let D := 2*a+2*b-1
  let N := a*b*c
  let s := c*t
  let R := N ⌈/⌉ D
  have hc : 0<c := by dsimp [c]; omega
  have hD : 0<D := by dsimp [D]; omega
  change 4≤a at ha
  have hden : a+b+c-2=D := by dsimp [c,D]; omega
  change s-(N ⌈/⌉ (a+b+c-2)) = c*(t*D-a*b)/D
  rw [hden]
  change s-R = c*(t*D-a*b)/D
  have heq : s*D=c*(t*D) := by dsimp only [s]; ac_rfl
  have hN : N=c*(a*b) := by dsimp only [N]; ac_rfl
  have hdiff : s*D-N=c*(t*D-a*b) := by
    rw [heq,hN]
    exact (Nat.mul_sub_left_distrib c (t*D) (a*b)).symm
  rw [←hdiff]
  have hupper : N ≤ D*R := (ceilDiv_le_iff_le_mul hD).mp (Nat.le_refl R)
  by_cases h : s≤R
  · rw [Nat.sub_eq_zero_of_le h]
    have hl : s*D-N<D := by
      by_cases h0 : R=0
      · have hs0 : s=0 := by omega
        rw [hs0,Nat.zero_mul,Nat.zero_sub]
        exact hD
      · have hu : (R-1)*D < N := by
          by_contra! hh
          have hh' : N≤D*(R-1) := by simpa only [Nat.mul_comm] using hh
          have bad : R≤R-1 := (ceilDiv_le_iff_le_mul hD).mpr hh'
          omega
        have hid : (R-1)*D+D=R*D := by
          calc (R-1)*D+D = (R-1+1)*D := by rw [Nat.add_mul,Nat.one_mul]
            _ = R*D := by rw [show R-1+1=R by omega]
        have hp := Nat.mul_le_mul_right D h
        omega
    exact (Nat.div_eq_of_lt hl).symm
  · have hRs : R≤s := by omega
    have hle : (s-R)*D≤s*D-N := by
      rw [Nat.sub_mul]
      have hn : N≤R*D := by simpa only [Nat.mul_comm] using hupper
      omega
    have hlt : s*D-N<(s-R+1)*D := by
      rw [Nat.add_mul,Nat.one_mul,Nat.sub_mul]
      by_cases hzero : R=0
      · rw [hzero,Nat.zero_mul,Nat.sub_zero]
        omega
      · have hL : (R-1)*D<N := by
          by_contra! hh
          have hh' : N≤D*(R-1) := by simpa only [Nat.mul_comm] using hh
          have bad : R≤R-1 := (ceilDiv_le_iff_le_mul hD).mpr hh'
          omega
        have hid : (R-1)*D+D=R*D := by
          calc (R-1)*D+D = (R-1+1)*D := by rw [Nat.add_mul,Nat.one_mul]
            _ = R*D := by rw [show R-1+1=R by omega]
        have hm := Nat.mul_le_mul_right D hRs
        omega
    exact Nat.le_antisymm ((Nat.le_div_iff_mul_le hD).mpr hle)
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr hlt))

#print axioms third_owner_shortfall105
end RectangularH3.EarlyTransport46
