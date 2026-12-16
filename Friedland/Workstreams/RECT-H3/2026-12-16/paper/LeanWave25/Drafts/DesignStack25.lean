import Wave24DesignResidual
import SteinerMixedGate24
import SteinerResolvedGate24

namespace RectangularH3.SubmissionWave25
open SubmissionWave22 SubmissionWave23 SubmissionWave24 ShortPencil

abbrev Catalog25 := Steiner.extendedCatalog

/-- Use disjunction, not a heuristic count, to unite the exact arbitrary-format witnesses. -/
def DesignStack25 (G : ℕ → ℕ → ℕ → Prop) (a b c : ℕ) : Prop :=
  Steiner.FanoCertified a b c ∨ Steiner.MixedCertified a b c ∨
  Steiner.ResolvedCertified Catalog25 a b c ∨ G a b c

theorem design_stack_grid25 {G : ℕ → ℕ → ℕ → Prop}
    (hG : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    {a b c : ℕ} (h : DesignStack25 G a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h|h
  · exact Steiner.fano_certified_grid h
  · exact Steiner.mixed_certified_grid h
  · exact Steiner.resolved_certified_grid Steiner.extendedCatalog_sound h
  · exact hG a b c h

theorem with_design_stack25 {S : Prop} {G : ℕ → ℕ → ℕ → Prop}
    (hG : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔
      (S ∧ NarrowDesign24 Catalog25 (DesignStack25 G) 12 ∧
        NearDesign24 Catalog25 (DesignStack25 G) ∧
        LongDesign24 Catalog25 (DesignStack25 G)) :=
  with_design24 (fun _ _ _ hs => design_stack_grid25 hG hs)
    (with_catalog23 Steiner.extendedCatalog_sound h)

abbrev DesignOnly25 := DesignStack25 (fun _ _ _ => False)

theorem with_design_only25 {S : Prop}
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔
      (S ∧ NarrowDesign24 Catalog25 DesignOnly25 12 ∧
        NearDesign24 Catalog25 DesignOnly25 ∧ LongDesign24 Catalog25 DesignOnly25) :=
  with_design_stack25 (fun _ _ _ h => False.elim h) h

#print axioms design_stack_grid25
#print axioms with_design_stack25
end RectangularH3.SubmissionWave25
