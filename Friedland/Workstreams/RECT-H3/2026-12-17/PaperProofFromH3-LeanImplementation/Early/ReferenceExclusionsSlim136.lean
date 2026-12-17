import EarlyFiveShort136
import EarlyDiagonal127
import Mathlib.Tactic.Linarith

/-! The four exact official exclusions from the pinned reduction itself.
Using the verified diagonal and inherited FiveSlice demonstrations, no witness
for these four leaves is supplied as an extra premise. -/
namespace RectangularH3.Backwards107
open scoped Nat

private theorem rank_four_super136 {b : ℕ} (hb : 4 ≤ b) :
    expected 4 b (b+1) = 2*b := by
  unfold expected
  rw [show 4+b+(b+1)-2 = 2*b+3 by omega]
  have hpos : (0 : ℕ) < 2*b+3 := by omega
  refine Nat.le_antisymm ((ceilDiv_le_iff_le_mul hpos).mpr (by nlinarith)) ?_
  by_contra! hlo
  have hu := (ceilDiv_le_iff_le_mul hpos).mp (show
    (4*b*(b+1)) ⌈/⌉ (2*b+3) ≤ 2*b-1 by omega)
  have hx : (2*b+3)*(2*b-1)+(2*b+3) = (2*b+3)*(2*b) := by
    rw [← Nat.mul_succ, show (2*b-1).succ = 2*b by omega]
  nlinarith

private theorem rank_four_diag136 {b : ℕ} (hb : 4 ≤ b) :
    expected 4 b (L 4 b) = 2*b := by
  unfold expected L
  have hpos : (0 : ℕ) < 2*(4+b-2) := by omega
  rw [show 4+b+(4+b-2)-2 = 2*(4+b-2) by omega,
    show 4*b*(4+b-2) = (2*(4+b-2))*(2*b) by ring]
  refine Nat.le_antisymm ((ceilDiv_le_iff_le_mul hpos).2 le_rfl) ?_
  apply Nat.le_of_mul_le_mul_left _ hpos
  exact (ceilDiv_le_iff_le_mul hpos).1 le_rfl

private theorem four_super_from_even136 {b : ℕ} (hs : Strict 4 b (b+1)) :
    Goal 4 b (b+1) := by
  apply early_even_diagonal_grid127 hs
  exact ⟨.inl ⟨2,rfl⟩, by unfold L; omega,
    (rank_four_super136 hs.ordered₁).trans (rank_four_diag136 hs.ordered₁).symm⟩

theorem goal_of_child_or_official_exclusion_slim136 {a b c : ℕ}
    (hs : Strict a b c) (rest : child a b c → Goal a b c) : Goal a b c := by
  by_cases hA : a = 4 ∧ c = b + 1
  · obtain ⟨rfl, rfl⟩ := hA
    exact four_super_from_even136 hs
  have hneA : (a, c) ≠ (4, b + 1) := fun h => hA ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  by_cases h5 : a = 5 ∧ c = b + 1
  · obtain ⟨rfl, rfl⟩ := h5
    exact short_five_plus_one136 hs.ordered₁
  have hne5 : (a, c) ≠ (5, b + 1) := fun h => h5 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  by_cases hB : ∃ k : ℕ, (a, b, c) = (4, 2 * k, 2 * k + 2)
  · obtain ⟨k, hk⟩ := hB
    have ha4 : a = 4 := congrArg Prod.fst hk
    have hb2 : b = 2 * k := congrArg (fun t => t.2.1) hk
    have hc2 : c = 2 * k + 2 := congrArg (fun t => t.2.2) hk
    subst ha4; subst hb2; subst hc2
    have hab := hs.ordered₁
    rw [show 2*k+2 = L 4 (2*k) by unfold L; omega]
    exact even_diagonal_grid127 (by decide) hab (.inl ⟨2,rfl⟩)
  have hneB : ∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2) := fun k hk => hB ⟨k, hk⟩
  by_cases hC : ∃ k : ℕ, (a, b, c) = (6, 2 * k, 2 * k + 4)
  · obtain ⟨k, hk⟩ := hC
    have ha6 : a = 6 := congrArg Prod.fst hk
    have hb2 : b = 2 * k := congrArg (fun t => t.2.1) hk
    have hc2 : c = 2 * k + 4 := congrArg (fun t => t.2.2) hk
    subst ha6; subst hb2; subst hc2
    have hab := hs.ordered₁
    rw [show 2*k+4 = L 6 (2*k) by unfold L; omega]
    exact even_diagonal_grid127 (by decide) (by omega) (.inl ⟨3,rfl⟩)
  have hneC : ∀ k : ℕ, (a, b, c) ≠ (6, 2 * k, 2 * k + 4) := fun k hk => hC ⟨k, hk⟩
  exact rest ⟨hneA,hne5,hneB,hneC⟩

/-- Full official rectangular H3 is equivalent to its four-exclusion child,
without assuming the four already-proved infinite families. -/
theorem reference_h3_iff_child_slim136 : Reference.H3 ↔ Reference.H2 := by
  constructor
  · intro h a b c ha hb hc hu _ _ _ _
    exact h a b c ha hb hc hu
  · intro h a b c ha hb hc hu
    exact goal_of_child_or_official_exclusion_slim136 ⟨ha,hb,hc,hu⟩
      (fun ⟨hA,h5,hB,hC⟩ => h a b c ha hb hc hu hA h5 hB hC)

/-- Keeps the three fixed middle-grid obligations explicit, and asks the
remaining PaperRows *only* on the genuine official child. -/
theorem literal_h3_iff_paperRows_child_slim136 (m : Middle) : Reference.H3 ↔ PaperRows child :=
  reference_h3_iff_child_slim136.trans (literal_child_iff_paperRows m)

#print axioms goal_of_child_or_official_exclusion_slim136
#print axioms reference_h3_iff_child_slim136
#print axioms literal_h3_iff_paperRows_child_slim136
end RectangularH3.Backwards107
