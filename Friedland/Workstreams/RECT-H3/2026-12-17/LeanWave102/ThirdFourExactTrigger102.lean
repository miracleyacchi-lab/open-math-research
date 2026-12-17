import ThirdGapCheckedGates101

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Exact arithmetic trigger for the direct four-owner chart. The scalar
`W+4-4*T` is 1,2,3 or 4, determined by the residue of W modulo 4. -/
theorem third_four_trigger_iff102 {a b : ℕ} (ha : 4≤a) :
    let D := 2*a+2*b-1
    let W := a*(2*b+3)
    let T := W ⌈/⌉ 4
    thirdLiteralExpected101 a b (a+b+1)=T ↔ a*(6*a-3)<(W+4-4*T)*D := by
  let D := 2*a+2*b-1
  let N := a*b*(a+b+1)
  let W := a*(2*b+3)
  let R := thirdLiteralExpected101 a b (a+b+1)
  let T := W ⌈/⌉ 4
  have hD : 0<D := by dsimp [D]; omega
  have hden : a+b+(a+b+1)-2=D := by dsimp [D]; omega
  have hR : R=N ⌈/⌉ D := by simp only [R,thirdLiteralExpected101,hden,N]
  have hleft : 4*N+a*(6*a-3)=W*D := by
    have hD1 : D+1=2*a+2*b := by dsimp [D]; omega
    have h6 : 6*a-3+3=6*a := by omega
    have h₁ := congrArg (fun t : ℕ => W*t) hD1
    have h₂ := congrArg (fun t : ℕ => a*t) h6
    dsimp [W,N] at *
    nlinarith only [h₁,h₂]
  have hWt : W≤4*T := (ceilDiv_le_iff_le_mul (by decide : 0<4)).mp le_rfl
  have hTp : 0<T := by
    have hW : 0<W := Nat.mul_pos (by omega) (by omega)
    omega
  have hRT : R≤T := by
    rw [hR,ceilDiv_le_iff_le_mul hD]
    have h := Nat.mul_le_mul_right D hWt
    nlinarith only [h,hleft]
  have htrig : R=T ↔ D*(T-1)<N := by
    constructor
    · intro he
      by_cases hd : D*(T-1)<N
      · exact hd
      · have hh : R ≤ T-1 := by
          rw [hR,ceilDiv_le_iff_le_mul hD]
          omega
        omega
    · intro hd
      have hh : ¬ R≤T-1 := by
        rw [hR,ceilDiv_le_iff_le_mul hD]
        omega
      omega
  have hTlt : 4*(T-1)<W := by
    by_cases hd : 4*(T-1)<W
    · exact hd
    · have hh : T≤T-1 := (ceilDiv_le_iff_le_mul (by decide : 0<4)).mpr (by omega)
      omega
  have hslice : W+4-4*T+4*(T-1)=W := by omega
  have hmul := congrArg (fun x : ℕ => x*D) hslice
  change (W+4-4*T+4*(T-1))*D=W*D at hmul
  rw [Nat.add_mul,Nat.mul_assoc 4,Nat.mul_comm (T-1) D] at hmul
  change R=T ↔ a*(6*a-3)<(W+4-4*T)*D
  rw [htrig]
  omega

#print axioms third_four_trigger_iff102
end RectangularH3.EarlyTransport46
