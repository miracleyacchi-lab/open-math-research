import Wave26DominatedResidual
import SteinerLegacy26
import MixedOptimal27

namespace RectangularH3.SubmissionWave26
open SubmissionWave22 SubmissionWave21 ShortPencil

def ConstructedGate27 (G : ℕ → ℕ → ℕ → Prop) (a b c : ℕ) : Prop :=
  Steiner.AllSteinerCertified a b c ∨ Steiner.MixedOptimalCertified a b c ∨ G a b c

theorem constructed_gate_grid27 {G : ℕ → ℕ → ℕ → Prop}
    (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    {a b c : ℕ} (h : ConstructedGate27 G a b c) : GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact Steiner.all_steiner_certified_grid h
  · exact Steiner.mixed_optimal_certified_grid h
  · exact sound a b c h

theorem constructed_dominates27 (G : ℕ → ℕ → ℕ → Prop) : Dominates26 (ConstructedGate27 G) := by
  intro a b c h
  exact Or.inl (h.elim Steiner.all_steiner_of_tri Steiner.all_steiner_of_binary)

theorem with_constructed_gate27 {S : Prop} {G : ℕ → ℕ → ℕ → Prop}
    (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowMinimal26 (ConstructedGate27 G) 12 ∧
      NearMinimal26 (ConstructedGate27 G) ∧ LongMinimal26 (ConstructedGate27 G)) :=
  with_minimal26 (fun _ _ _ hg => constructed_gate_grid27 sound hg) (constructed_dominates27 G) h

/-- The official target, with both homogeneous and heterogeneous witnesses
removed from all three residual branches. -/
theorem official_target_iff_constructed27 :
    H3Exact ↔
      (SmallRefined21 ∧ NarrowMinimal26 (ConstructedGate27 (fun _ _ _ => False)) 12 ∧
        NearMinimal26 (ConstructedGate27 (fun _ _ _ => False)) ∧
        LongMinimal26 (ConstructedGate27 (fun _ _ _ => False))) :=
  with_constructed_gate27 (fun _ _ _ h => False.elim h) official_target_iff_combined22

#print axioms with_constructed_gate27
#print axioms official_target_iff_constructed27
end RectangularH3.SubmissionWave26
