import BandD8Physical1104

namespace RectangularH3.LowDeficit.BAND.D8Terminal

private abbrev m : ℕ := 2147483647
private abbrev a : ℕ := 48271

/-- Binary modular evaluation of the original sequential seed-1 Park–Miller
state. This avoids kernel recursion through 21,000 chronological draws. -/
private def pmFast (n : ℕ) : ℕ :=
  if _h : n = 0 then 1 else
    let z := pmFast (n/2)
    (z*z*(if n%2=0 then 1 else a)) % m
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

private theorem pmFast_pow (n : ℕ) : pmFast n = a^n % m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [pmFast]
    split
    · rename_i h0
      subst n
      decide
    · rename_i h0
      dsimp only
      rw [ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))]
      have hr : (if n%2=0 then 1 else a) = a^(n%2) := by
        have hl := Nat.mod_lt n (by decide : 0<2)
        rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> simp [h]
      rw [hr]
      let z := a^(n/2)
      let b := a^(n%2)
      change ((z%m)*(z%m)*b)%m = a^n%m
      calc
        _ = ((z%m)*((z%m)*b))%m := by rw [mul_assoc]
        _ = (z*((z%m)*b))%m := Nat.mod_mul_mod _ _ _
        _ = ((z%m)*(z*b))%m := by rw [mul_left_comm z (z%m) b]
        _ = (z*z*b)%m := by rw [Nat.mod_mul_mod, ← mul_assoc]
        _ = _ := by
          dsimp [z,b]
          have hsum : n/2+n/2+n%2 = n := by omega
          rw [← pow_add, ← pow_add, hsum]

private theorem pmState_pow (n : ℕ) : pmState 1 n = a^n%m := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pmState, pmNext, ih, Nat.mod_mul_mod, pow_succ]

private theorem pmFast_read (n : ℕ) : pmFast n = pmState 1 n :=
  (pmFast_pow n).trans (pmState_pow n).symm

private abbrev d8 := case3aD8Input1104
private def xData : Array ℕ := #[1,566,513,111,132,585,294,684,439,187,391,87,823]
private def yData : Array ℕ := #[1,233,72,773,72,563,10,496,672,562,862,419,684,890,18,588,419,526,792,261,816,107,810,850,625,369,214,159,608,710,86,843,876,669,372,746,516,949]
def x375 (i : Fin 13) : ZMod 1009 := (xData[i.val]! : ZMod 1009)
def y375 (i : Fin 38) : ZMod 1009 := (yData[i.val]! : ZMod 1009)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem x375_actual (i : Fin 13) :
    d8.coordX (⟨375,by decide⟩ : Fin d8.r) i = x375 i := by
  have h : ∀ j : Fin 13,
      (if j.val=0 then 1 else pmFast (18375+j.val-1+1)%1009) = xData[j.val]! :=
    by decide +kernel
  have h' := congrArg (fun t : ℕ => (t : ZMod 1009)) (h i)
  by_cases h0 : i.val=0
  · simpa only [EndpointInput.coordX, if_pos h0, Nat.cast_one, x375] using h'
  · simpa only [EndpointInput.coordX, EndpointInput.draw, if_neg h0, pmFast_read, x375, show 375*d8.L=18375 by decide] using h'

theorem y375_actual (i : Fin 38) :
    d8.coordY (⟨375,by decide⟩ : Fin d8.r) i = y375 i := by
  have h : ∀ j : Fin 38,
      (if j.val=0 then 1 else pmFast (18375+12+j.val-1+1)%1009) = yData[j.val]! :=
    by decide +kernel
  have h' := congrArg (fun t : ℕ => (t : ZMod 1009)) (h i)
  by_cases h0 : i.val=0
  · simpa only [EndpointInput.coordY, if_pos h0, Nat.cast_one, y375] using h'
  · simpa only [EndpointInput.coordY, EndpointInput.draw, if_neg h0, pmFast_read, y375, show 375*d8.L=18375 by decide, show 13-1=12 by decide] using h'

#print axioms y375_actual
end RectangularH3.LowDeficit.BAND.D8Terminal
