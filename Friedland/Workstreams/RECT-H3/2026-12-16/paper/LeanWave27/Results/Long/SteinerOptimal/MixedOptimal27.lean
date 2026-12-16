import MixedAllGeometry27
import MixedOptimalArith26

namespace RectangularH3.ShortPencil.Steiner

def MixedOptimalGate (a b c r : ℕ) : Prop :=
  a≤b ∧ 0<L a b ∧ OptimizedMixBudget (a*b-r) (L a b) a c r

def MixedOptimalCertified (a b c : ℕ) : Prop :=
  let r := expected a b c
  MixedOptimalGate a b c r ∨ MixedOptimalGate a c b r ∨ MixedOptimalGate b c a r

instance (a b c r : ℕ) : Decidable (MixedOptimalGate a b c r) := by
  unfold MixedOptimalGate
  infer_instance

instance (a b c : ℕ) : Decidable (MixedOptimalCertified a b c) := by
  unfold MixedOptimalCertified
  infer_instance

theorem mixed_optimal_grid {a b c r : ℕ} (h : MixedOptimalGate a b c r) : GridSpan a b c r := by
  obtain ⟨hab,hL,h⟩ := h
  obtain ⟨u,v,p,q,rfl,hp,ha,hq,hqa,hm,hpair,htriple⟩ := (optimized_mix_budget_iff hL).mp h
  rw [Nat.mul_sub_left_distrib] at hpair htriple
  exact two_three_grid hab hp ha hq hqa hm (by omega) (by omega)

theorem mixed_optimal_certified_grid {a b c : ℕ} (h : MixedOptimalCertified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact mixed_optimal_grid h
  · exact Boundary.Matching.swap_last (mixed_optimal_grid h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (mixed_optimal_grid h))

#print axioms mixed_optimal_certified_grid
end RectangularH3.ShortPencil.Steiner
