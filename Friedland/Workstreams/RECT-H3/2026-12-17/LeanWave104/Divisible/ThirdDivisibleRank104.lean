import ThirdGapCheckedGates101

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Exact structure of a divisible third-gap rank. No finite threshold or
four-owner equality is needed. The uniform owner count m obeys 2m=b+1 and m≤a. -/
theorem third_divisible_rank104 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (hdiv : a ∣ thirdLiteralExpected101 a b (a+b+1)) :
    ∃ m, thirdLiteralExpected101 a b (a+b+1)=a*m ∧ b+1=2*m ∧ m≤a := by
  let D := 2*a+2*b-1
  let N := a*b*(a+b+1)
  let R := thirdLiteralExpected101 a b (a+b+1)
  let W := a*(2*b+3)
  obtain ⟨m,hm⟩ := hdiv
  change R=a*m at hm
  have hD : 0<D := by dsimp [D]; omega
  have hden : a+b+(a+b+1)-2=D := by dsimp [D]; omega
  have hR : R=N ⌈/⌉ D := by simp only [R,thirdLiteralExpected101,hden,N]
  have hN : N≤D*(a*m) := (ceilDiv_le_iff_le_mul hD).1 (hR ▸ hm.le)
  have hD1 : D+1=2*a+2*b := by dsimp [D]; omega
  have hp : 0<a*b := Nat.mul_pos (by omega) (by omega)
  have hN2 : 2*N=(a*b)*(D+3) := by
    dsimp [N]
    have h := congrArg (fun t : Nat => a*b*t) hD1
    nlinarith only [h]
  have hlo : b+1≤2*m := by
    by_contra! hh
    have hc := Nat.mul_le_mul_left a (show 2*m≤b by omega)
    have hc' := Nat.mul_le_mul_left D hc
    have hpos : 0<3*(a*b) := by omega
    nlinarith only [hN2,hN,hc',hpos]
  have hle : 2*m≤b+1 := by
    by_contra! hh
    have hw := Nat.mul_le_mul_left a (show 2*b+4≤4*m by omega)
    have hw' : W≤4*(R-1) := by
      have h₁ : 0<R := by
        have hm0 : 0<m := by omega
        rw [hm]
        exact Nat.mul_pos (by omega) hm0
      have h₂ : 4*(R-1)+4=4*R := by omega
      dsimp [W]
      nlinarith only [hw,hm,h₂,ha]
    have hWN : 4*N≤W*D := by
      have hs : 6*a-3+3=6*a := by omega
      have h₁ := congrArg (fun t : Nat => W*t) hD1
      have h₂ := congrArg (fun t : Nat => a*t) hs
      have h₃ : 0≤a*(6*a-3) := Nat.zero_le _
      dsimp [W,N] at *
      nlinarith only [h₁,h₂,h₃]
    have hprod := Nat.mul_le_mul_right D hw'
    have hbound : N≤D*(R-1) := by nlinarith only [hprod,hWN]
    have bad : R≤R-1 := by exact hR.le.trans ((ceilDiv_le_iff_le_mul hD).2 hbound)
    have hr : 0<R := hm ▸ Nat.mul_pos (by omega) (by omega)
    omega
  have hbm : b+1=2*m := by omega
  have hbiden : 2*b*(a+b+1)+2*a=(b+1)*D+b+1 := by
    have hh := congrArg (fun t : Nat => (b+1)*t) hD1
    nlinarith only [hh]
  have hc := congrArg (fun t : Nat => a*D*t) hbm
  have hd := congrArg (fun t : Nat => a*t) hbiden
  dsimp only [N] at hN
  have hbwide : a*b+a≤2*a*a := by nlinarith only [hc,hd,hN]
  have hbm' := congrArg (fun t : Nat => a*t) hbm
  have hmwide : a*m≤a*a := by nlinarith only [hbm',hbwide]
  exact ⟨m,hm,hbm,Nat.le_of_mul_le_mul_left hmwide (by omega)⟩

#print axioms third_divisible_rank104
end RectangularH3.EarlyTransport46
