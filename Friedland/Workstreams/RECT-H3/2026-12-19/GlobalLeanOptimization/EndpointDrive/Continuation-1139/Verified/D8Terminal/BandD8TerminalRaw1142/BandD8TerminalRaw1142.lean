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
private def xData : Array ℕ := #[1,366,960,649,165,95,914,568,71,361,274,963,905]
private def yData : Array ℕ := #[1,901,765,434,910,588,963,302,940,530,478,463,24,766,801,53,96,174,638,882,516,782,845,227,380,506,512,898,546,516,454,256,389,720,423,56,87,191]
def x436 (i : Fin 13) : ZMod 1009 := (xData[i.val]! : ZMod 1009)
def y436 (i : Fin 38) : ZMod 1009 := (yData[i.val]! : ZMod 1009)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem x436_actual (i : Fin 13) :
    d8.coordX (⟨436,by decide⟩ : Fin d8.r) i = x436 i := by
  have h : ∀ j : Fin 13,
      (if j.val=0 then 1 else pmFast (21364+j.val-1+1)%1009) = xData[j.val]! :=
    by decide +kernel
  have h' := congrArg (fun t : ℕ => (t : ZMod 1009)) (h i)
  by_cases h0 : i.val=0
  · simpa only [EndpointInput.coordX, if_pos h0, Nat.cast_one, x436] using h'
  · simpa only [EndpointInput.coordX, EndpointInput.draw, if_neg h0, pmFast_read, x436, show 436*d8.L=21364 by decide] using h'

theorem y436_actual (i : Fin 38) :
    d8.coordY (⟨436,by decide⟩ : Fin d8.r) i = y436 i := by
  have h : ∀ j : Fin 38,
      (if j.val=0 then 1 else pmFast (21364+12+j.val-1+1)%1009) = yData[j.val]! :=
    by decide +kernel
  have h' := congrArg (fun t : ℕ => (t : ZMod 1009)) (h i)
  by_cases h0 : i.val=0
  · simpa only [EndpointInput.coordY, if_pos h0, Nat.cast_one, y436] using h'
  · simpa only [EndpointInput.coordY, EndpointInput.draw, if_neg h0, pmFast_read, y436, show 436*d8.L=21364 by decide, show 13-1=12 by decide] using h'

theorem terminal_weights_actual :
    case3aD8WindowWeight1104 ⟨61,by decide⟩ ⟨373,by decide⟩ = 348 ∧
    case3aD8WindowWeight1104 ⟨61,by decide⟩ ⟨374,by decide⟩ = 801 := by
  constructor
  all_goals
    rw [case3aD8WindowWeight1104, if_pos (by decide)]
    unfold EndpointInput.bandWeight EndpointInput.draw
    rw [← pmFast_read]
    decide +kernel

#print axioms x436_actual
#print axioms y436_actual
#print axioms terminal_weights_actual
end RectangularH3.LowDeficit.BAND.D8Terminal
