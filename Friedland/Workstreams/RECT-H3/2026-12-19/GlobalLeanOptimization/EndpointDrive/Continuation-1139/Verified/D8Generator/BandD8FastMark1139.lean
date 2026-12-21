import BandD8Physical1104

namespace RectangularH3.LowDeficit.BAND

private abbrev pmod : Nat := 2147483647

/-- Binary modular evaluation of precisely the same Park--Miller state.
Fuel bounds are proved below; the 0-fuel branch is not a fallback used
for any positive exponent in the actual coordinates. -/
def bandPmPow1139 : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, n =>
      let t := bandPmPow1139 fuel (n/2)
      (t*t * (if n%2=0 then 1 else 48271)) % pmod

theorem bandPmPow_eq1139 (fuel n : Nat) (h : n < 2^fuel) :
    bandPmPow1139 fuel n = 48271^n % pmod := by
  induction fuel generalizing n with
  | zero =>
      have hn : n=0 := by simp at h; omega
      subst n
      rfl
  | succ f ih =>
      have hh : n/2 < 2^f := by
        rw [pow_succ] at h
        omega
      rw [bandPmPow1139, ih (n/2) hh]
      have hs : 48271^n =
          48271^(n/2) * 48271^(n/2) * (if n%2=0 then 1 else 48271) := by
        have he : n = (n/2 + n/2) + n%2 := by omega
        calc
          48271^n = 48271^((n/2+n/2)+n%2) := congrArg (fun k : Nat => 48271^k) he
          _ = _ := by
            rw [pow_add, pow_add]
            have hv : n%2=0 ∨ n%2=1 := by omega
            rcases hv with hv|hv <;> simp [hv]
      rw [hs]
      let a := (48271:Nat)^(n/2)
      let d := if n%2=0 then (1:Nat) else 48271
      change ((a%pmod)*(a%pmod)*d)%pmod = (a*a*d)%pmod
      calc
        _ = ((((a%pmod)*(a%pmod))%pmod)*d)%pmod := (Nat.mod_mul_mod _ _ _).symm
        _ = (((a*a)%pmod)*d)%pmod := by rw [← Nat.mul_mod a a pmod]
        _ = _ := Nat.mod_mul_mod _ _ _

theorem band_pmState_one_eq_fast1139 (fuel n : Nat) (h : n < 2^fuel) :
    pmState 1 n = bandPmPow1139 fuel n := by
  rw [bandPmPow_eq1139 fuel n h]
  induction n with
  | zero => rfl
  | succ n ih =>
      have hlt : n < 2^fuel := by omega
      rw [pmState, pmNext, ih hlt, pow_succ]
      exact Nat.mod_mul_mod _ _ _

private abbrev d8 := case3aD8Input1104

/-- Each raw X coordinate is evaluated by at most 15 modular-squaring
steps, on the original mark index and before the ZMod 1009 cast. -/
theorem case3aD8_coordX_fast1139 (t : Fin d8.r) (i : Fin d8.a) :
    d8.coordX t i = if i.val=0 then 1 else
      ((bandPmPow1139 15 (t.val*49+i.val) % 1009 : Nat) : ZMod 1009) := by
  by_cases hi : i.val=0
  · simp [EndpointInput.coordX,hi]
  · rw [if_neg hi, EndpointInput.coordX, if_neg hi]
    have ht : t.val < 437 := t.isLt
    have hp : i.val < 13 := i.isLt
    have hind : t.val*49+i.val-1+1 = t.val*49+i.val := by omega
    have hb : t.val*49+i.val < 2^15 := by norm_num; omega
    change (((pmState 1 (t.val*49+i.val-1+1)) % 1009 : Nat) : ZMod 1009) = _
    rw [hind, band_pmState_one_eq_fast1139 15 _ hb]

/-- Same solver for the raw Y coordinate, with the unmodified X-prefix
offset of 12 words in each 49-word mark. -/
theorem case3aD8_coordY_fast1139 (t : Fin d8.r) (i : Fin d8.b) :
    d8.coordY t i = if i.val=0 then 1 else
      ((bandPmPow1139 15 (t.val*49+12+i.val) % 1009 : Nat) : ZMod 1009) := by
  by_cases hi : i.val=0
  · simp [EndpointInput.coordY,hi]
  · rw [if_neg hi, EndpointInput.coordY, if_neg hi]
    have ht : t.val < 437 := t.isLt
    have hp : i.val < 38 := i.isLt
    have hind : t.val*49+12+i.val-1+1 = t.val*49+12+i.val := by omega
    have hb : t.val*49+12+i.val < 2^15 := by
      norm_num
      omega
    change (((pmState 1 (t.val*49+12+i.val-1+1)) % 1009 : Nat) : ZMod 1009) = _
    rw [hind, band_pmState_one_eq_fast1139 15 _ hb]

#print axioms bandPmPow_eq1139
#print axioms band_pmState_one_eq_fast1139
#print axioms case3aD8_coordX_fast1139
#print axioms case3aD8_coordY_fast1139
end RectangularH3.LowDeficit.BAND
