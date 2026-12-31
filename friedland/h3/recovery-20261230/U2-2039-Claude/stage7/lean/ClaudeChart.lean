import CanonicalJointU2ActualRectangleAndU3ElevenTwelveSegment2Dec25
import U2CanonicalTruePositiveRankDenominatorsOfAllSecondLeafIntegerRectanglesDec25
import U2ActualP71FiveSixGate1011E
open RectangularH3
namespace RectangularH3.ClaudeChart

/-- The integer pivot chart of
`PaperPencil.u2_any_true_integer_rectangle_gives_the_original_critical_grid_throughout_the_whole_second_leaf_at_every_axis_from_twelve`
without `12 ≤ a`: the two rank inequalities that `12 ≤ a` supplied there
(`E+4 ≤ r`, `E^2 ≤ r*L`) are kept as hypotheses instead. -/
def Chart (a b c : ℕ) : Prop :=
  ∃ n m k o j B u T d : ℕ,
    deficit a b c = L a b + d ∧ 0 < d ∧ deficit a b c ≤ 3 * b ∧
    3 ≤ k ∧ k ≤ a ∧ k ≤ b ∧
    deficit a b c + 4 ≤ expected a b c ∧
    deficit a b c ^ 2 ≤ expected a b c * d ∧
    deficit a b c ^ 2 ≤ expected a b c * L a b ∧
    (b - (k - 1)) * deficit a b c ^ 2 ≤ k * (b - (k - 1) - (k - 1)) * d * L a b ∧
    k - 1 ≤ b - (k - 1) ∧
    k = n + 2 + m ∧ o = n + 2 + m * (n + 1) ∧
    deficit a b c = (n + 1) * B + u ∧ u ≤ B ∧ o + j = a ∧ B + k = b ∧
    k ≤ T ∧ (a - 1) * k ≤ j * T ∧ T * (n + 2) ≤ B

/-- Every format with the chart has the original critical grid, for every `a`. -/
theorem grid {a b c : ℕ} (st : Strict a b c) (h : Chart a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n, m, k, o, j, B, u, T, d, hE, hd, h3b, hk3, hka, hkb, h4, hs1, hs2, hlast, hkk,
    hk, ho, hEB, hu, hoj, hBk, hkT, hjT, hTB⟩ := h
  have hpay := Gale.m2_true_ceil_pays_712_1011 st
  have hab := st.ordered₁
  have hbc := st.ordered₂
  have hcr := (Gale.u2_original_rank_supplies_the_exact_physical_period_slack st hd hE).1
  have hkr : k ≤ expected a b c := by omega
  have hB : B = b - k := by omega
  subst hB
  let mark : Fin k ↪ Fin (expected a b c) := Fin.castLEEmb hkr
  have hsub : a * b - expected a b c = (n + 1) * (b - k) + u := by omega
  have hjT' : (o + j - 1) * k ≤ j * T := by rw [hoj]; exact hjT
  have bank := PaperPencil.u2_arbitrary_original_native_pivot_rectangle_pays_the_all_q_physical_bank
    (a := a) (b := b) (r := expected a b c) (n := n) (m := m) (B := b - k) (j := j) (k := k)
    (h := n + 2) (o := o) (T := T) (u := u) rfl hk ho hsub hu hoj hBk (by omega) hkT hjT' hTB
    (O := Fin (expected a b c - c)) mark
  exact PaperPencil.u2_any_unrounded_integral_bank_pays_original_Gale_grid_throughout_the_low_defect_range_at_both_true_rank_denominators
    st hd hE h3b hk3 hka hkb h4 hs1 hs2 hlast hkk mark bank

end RectangularH3.ClaudeChart
