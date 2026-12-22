import RankTopThreshold0534
import FiniteRankBoxConsumer0450

namespace RectangularH3.Backwards107

/-- Exact finite-box rank obligations with the terminal third-axis
threshold eliminated from the numerical budget. The nonempty rank
window and *all* actual cuts remain explicit. -/
def RankIntervalBoxInputs0534 (hits : List Scope) : Prop :=
  ∀ a b r : ℕ, 4≤a → a≤b → 0<r →
    FiniteRankBox0450 a b r →
    expected a b (L a b+5)≤r →
    r<(a-3)*b →
    smallRankLow0225 a b r≤smallRankHigh0225 a b r →
    (∀ hit ∈ hits, ¬hit a b (smallRankHigh0225 a b r)) →
    GridSpan a b (smallRankHigh0225 a b r) r

theorem rank_interval_box_inputs_iff0534 (hits : List Scope) :
    FiniteRankBoxInputs0450 hits ↔ RankIntervalBoxInputs0534 hits := by
  constructor
  · intro h a b r ha hb hr hbox hl hd hw hcuts
    have hA : 13≤a := by rcases hbox with hbox|hbox|hbox <;> omega
    have hprod : (a-3)*b+3*b=a*b := by
      calc (a-3)*b+3*b = (a-3+3)*b := (Nat.add_mul _ _ _).symm
        _ = a*b := by rw [show a-3+3=a by omega]
    have hR : r<a*b := by omega
    exact h a b r ha hb hr hR hw hbox
      ((rank_top_lower_leaf_boundary0534 hA hb hR).mpr hl) (by omega) hcuts
  · intro h a b r ha hb hr hR hw hbox hl hd hcuts
    have hA : 13≤a := by rcases hbox with hbox|hbox|hbox <;> omega
    have hprod : (a-3)*b+3*b=a*b := by
      calc (a-3)*b+3*b = (a-3+3)*b := (Nat.add_mul _ _ _).symm
        _ = a*b := by rw [show a-3+3=a by omega]
    exact h a b r ha hb hr hbox
      ((rank_top_lower_leaf_boundary0534 hA hb hR).mp hl) (by omega) hw hcuts

#print axioms rank_interval_box_inputs_iff0534
end RectangularH3.Backwards107
