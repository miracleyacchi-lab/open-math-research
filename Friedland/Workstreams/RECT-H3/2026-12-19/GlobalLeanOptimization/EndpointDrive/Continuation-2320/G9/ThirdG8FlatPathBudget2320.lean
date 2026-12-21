import ThirdG8CalibratedFullCover2320
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangularH3.ThirdG9
open scoped BigOperators
variable {P A : Type*} [Fintype P]

def g8_tag_old_rank (t : G7StepBudgetCode P A) : ℕ := t.1.1.val+t.1.2.1.val

def g8_tag_rank_gain (t : G7StepBudgetCode P A) : ℕ :=
  match t.2 with
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 2

/-- Charging a chosen centre's later labels at the actual rank gain
is enough in the flat region. The prefix rank cost is not dropped. -/
theorem g8_flat_physical_step_charge (t : G7StepBudgetCode P A) (later : ℕ)
    (chosen : Prop) [Decidable chosen]
    (hFlat : g8_tag_old_rank t + 2*later + 1 ≤ Fintype.card P) :
    g8_tag_old_rank t + 1 + (if chosen then 2*later else 0) ≤
      g7_literal_branch_loss t + (if chosen then g8_tag_rank_gain t * later else 0) := by
  rcases t with ⟨c,b⟩
  rcases b with a | (b | (c' | d))
  all_goals
    by_cases h : chosen
    · simp only [g8_tag_old_rank,g8_tag_rank_gain,g7_literal_branch_loss,if_pos h,zero_mul,one_mul] at *
      omega
    · simp only [g8_tag_old_rank,g8_tag_rank_gain,g7_literal_branch_loss,if_neg h,zero_mul,one_mul] at *
      omega

/-- Exact assembly of the flat donor rank bound once each tag is
attached to its actual prior rank increments. Charge each contribution
to later labels in its own block, never to any other block. -/
theorem g8_flat_block_ledger_budget {B : Type*} {s : ℕ} {Old : Fin s → Type*}
    (tag : ∀ i, G7StepBudgetCode P (Old i))
    (part : Fin s → B) (sel : Fin s → Prop) [DecidablePred sel]
    [DecidableEq B]
    (hRank : ∀ i, g8_tag_old_rank (tag i) =
      ∑ j, if j < i ∧ part j=part i ∧ sel j then g8_tag_rank_gain (tag j) else 0)
    (hFlat : ∀ i,
      g8_tag_old_rank (tag i) +
          2 * (Finset.univ.filter fun j => i < j ∧ part i=part j).card + 1 ≤ Fintype.card P) :
    s + (∑ i, if sel i then 2 * (Finset.univ.filter fun j => i < j ∧ part i=part j).card else 0) ≤
      ∑ i, g7_literal_branch_loss (tag i) := by
  classical
  let later (i : Fin s) := (Finset.univ.filter fun j => i < j ∧ part i=part j).card
  have hCharge : (∑ i, g8_tag_old_rank (tag i)) =
      ∑ i, if sel i then g8_tag_rank_gain (tag i) * later i else 0 := by
    simp_rw [hRank]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : sel i
    · simp only [hi,and_true,if_pos]
      rw [← Finset.sum_filter]
      simp [later,Nat.mul_comm]
    · simp [hi]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    g8_flat_physical_step_charge (tag i) (later i) (sel i) (hFlat i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at hh
  rw [hCharge] at hh
  change s + (∑ i, if sel i then 2 * later i else 0) ≤ _
  omega

#print axioms g8_flat_physical_step_charge
#print axioms g8_flat_block_ledger_budget
end RectangularH3.ThirdG9
