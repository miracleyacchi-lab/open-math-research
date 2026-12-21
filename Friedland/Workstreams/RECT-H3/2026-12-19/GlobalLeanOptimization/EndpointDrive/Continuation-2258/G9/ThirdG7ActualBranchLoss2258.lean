import ThirdG7ActualNextBudget2258

namespace RectangularH3.ThirdG9
variable {P A : Type*} [Fintype P]

/-- The loss in the raw parameter count of the four literal residual
strata. A paired branch always has at least one live effective slot. -/
def g7_literal_branch_loss (t : G7StepBudgetCode P A) : ℕ :=
  let p := t.1.1.val
  let q := t.1.2.1.val
  let r := Fintype.card P
  match t.2 with
  | .inl _ => 2*r-p-q
  | .inr (.inl _) => r
  | .inr (.inr (.inl _)) => r
  | .inr (.inr (.inr _)) => p+q+1

/-- This is exact slot accounting of the calibrated PHYSICAL codes,
not a projection-dimension claim. The original raw axes contribute
a-r and b-r; the old centre increments and nonzero residual tests
are provided separately by `g7_actual_next_raw_roster_budget2258`. -/
theorem g7_raw_slots_plus_branch_loss (m a b : ℕ)
    (ha : Fintype.card P ≤ a) (hb : Fintype.card P ≤ b)
    (t : G7StepBudgetCode P A) :
    g7_step_budget_slots m t (a-Fintype.card P) (b-Fintype.card P)
      + g7_literal_branch_loss t = m+a+b := by
  classical
  rcases t with ⟨c,j⟩
  let p := c.1.val
  let q := c.2.1.val
  let r := Fintype.card P
  have hpq : p+q ≤ r := by
    have h := Fintype.card_le_of_injective c.2.2.c.cc c.2.2.c.cc.injective
    simpa only [Fintype.card_fin] using h
  rcases j with a' | (b' | (c' | t))
  · change ((m + (p+q)) + ((a-r)+(b-r))) + (2*r-p-q) = m+a+b
    omega
  · change (((m+(r-p-q)) + (p+q)) + ((a-r)+(b-r))) + r = m+a+b
    omega
  · change (((m+(r-p-q)) + (p+q)) + ((a-r)+(b-r))) + r = m+a+b
    omega
  · have hSmall : 0 < Fintype.card {i // i ∉ Set.range c.2.2.cc} :=
      Fintype.card_pos_iff.mpr ⟨t⟩
    rw [original_centre_free_slots,Fintype.card_fin] at hSmall
    change r - (q+p) > 0 at hSmall
    change (((m+(r-p-q)+(r-p-q-1)) + (p+q)) + ((a-r)+(b-r))) + (p+q+1) = m+a+b
    omega

#print axioms g7_raw_slots_plus_branch_loss
end RectangularH3.ThirdG9
