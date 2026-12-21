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

theorem w0_slice0_weight1312 :
    case3aD8WindowWeight1104 (0 : Fin 62) (0 : Fin 375) = (832 : ZMod 1009) := by
  rw [case3aD8WindowWeight1104, if_pos (by decide)]
  unfold EndpointInput.bandWeight EndpointInput.draw
  rw [← pmFast_read]
  decide +kernel

#print axioms w0_slice0_weight1312
end RectangularH3.LowDeficit.BAND.D8Terminal
