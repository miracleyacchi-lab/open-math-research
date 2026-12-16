import Early32PlateauCore
import DoubleResidual31

/-!
The cheap gate and the directed constructions can be tried at every
later third axis in the same critical interval, not just at its top.
The base equivalence uses no hypothesis about a wing or any other atlas.
An arbitrary extra pointwise grid lemma and an independently checked
short-roster equivalence can be plugged in before lifting.
-/
namespace RectangularH3.SubmissionWave32
open SubmissionWave21 SubmissionWave22 SubmissionWave26 ShortPencil

abbrev Pointwise32 (G : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, G a b c → GridSpan a b c (expected a b c)

def Pool32 (G : ℕ → ℕ → ℕ → Prop) (a b c : ℕ) : Prop :=
  DirectedGeneral31 a b c ∨ Wide.Certified a b c ∨ Wide.OddCertified a b c ∨ G a b c

abbrev Gate32 (G : ℕ → ℕ → ℕ → Prop) := Lift (Pool32 G)
abbrev Plain32 := Gate32 (fun _ _ _ => False)

theorem pool_grid32 {G : ℕ → ℕ → ℕ → Prop} (sound : Pointwise32 G) :
    Pointwise32 (Pool32 G) := by
  intro a b c h
  rcases h with d | w | o | g
  · exact constructed_gate_grid27 (G:=Steiner.Directed.Certified31)
      (fun _ _ _ hg => Steiner.Directed.certified_grid31 hg) d
  · exact Wide.certified_grid w
  · exact Wide.odd_certified_grid o
  · exact sound a b c g

theorem gate_grid32 {G : ℕ → ℕ → ℕ → Prop} (sound : Pointwise32 G) :
    Pointwise32 (Gate32 G) :=
  lift_grid (pool_grid32 sound)

theorem dominates32 (G : ℕ → ℕ → ℕ → Prop) : Dominates26 (Gate32 G) := by
  intro a b c h
  exact ⟨c,le_rfl,rfl,.inl (constructed_dominates27 Steiner.Directed.Certified31 a b c h)⟩

theorem official_with_plateau32 {G : ℕ → ℕ → ℕ → Prop} (sound : Pointwise32 G)
    {S : Prop} (e : SmallRefined21 ↔ S) :
    H3Exact ↔ (S ∧ NarrowMinimal26 (Gate32 G) 12 ∧
      NearMinimal26 (Gate32 G) ∧ LongMinimal26 (Gate32 G)) :=
  (with_minimal26 (gate_grid32 sound) (dominates32 G) official_target_iff_combined22).trans
    (and_congr e Iff.rfl)

theorem official_directed_plateau32 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowMinimal26 Plain32 12 ∧
      NearMinimal26 Plain32 ∧ LongMinimal26 Plain32) :=
  official_with_plateau32 (G:=fun _ _ _ => False) (fun _ _ _ h => h.elim) Iff.rfl

#print axioms official_directed_plateau32
end RectangularH3.SubmissionWave32
