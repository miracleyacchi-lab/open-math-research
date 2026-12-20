import G29Block01Raw
import Lean.Elab.Tactic.Omega
namespace RectangularH3.External.G29

def pmJump (n : Nat) : Nat :=
  if h : n = 0 then 1 else
    let v := pmJump (n / 2)
    if n % 2 = 0 then v*v % 2147483647
    else 48271*(v*v) % 2147483647
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem pmAt_mod_pow (n : Nat) : pmAt n = 48271^n % 2147483647 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pmAt, pmStep, ih, Nat.mul_mod_mod, Nat.pow_succ', Nat.mul_comm 48271]

theorem pmJump_mod_pow (n : Nat) : pmJump n = 48271^n % 2147483647 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [pmJump]
    split
    · rename_i h
      subst n
      rfl
    · rename_i h
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
      rw [ih (n/2) hdiv]
      split
      · rename_i he
        have hn : n = n/2 + n/2 := by omega
        conv_rhs => rw [hn, Nat.pow_add]
        simp [Nat.mul_mod_mod, Nat.mod_mul_mod]
      · rename_i ho
        have hn : n = n/2 + n/2 + 1 := by omega
        conv_rhs => rw [hn, Nat.pow_succ', Nat.pow_add]
        generalize 48271 ^ (n / 2) = x
        have hh : (x % 2147483647 * (x % 2147483647)) % 2147483647 =
            (x*x) % 2147483647 := by simp
        calc
          _ = 48271 * ((x % 2147483647 * (x % 2147483647)) % 2147483647) % 2147483647 :=
            (Nat.mul_mod_mod ..).symm
          _ = _ := by rw [hh, Nat.mul_mod_mod]

theorem pmAt_eq_jump (n : Nat) : pmAt n = pmJump n :=
  (pmAt_mod_pow n).trans (pmJump_mod_pow n).symm

#print axioms pmAt_eq_jump
end RectangularH3.External.G29
