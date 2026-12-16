import SubmissionScope
import Wave7Gates

/-! Same final assembly idea as the prior entry, with only newly closed
ranges added. The moving geometry work is not imported here. -/
namespace RectangularH3.SubmissionWave7

structure Residual (a b c : ℕ) : Prop extends Submission.Residual a b c where
  finite : ¬ NewFinite a b c
  short : ¬ NewShort a b c

abbrev Remaining : Prop :=
  ∀ a b c, Strict a b c → Residual a b c → GridSpan a b c (expected a b c)

theorem exact_iff_remaining (hf : FiniteCertificate) (hS : ShortCertificate) : H3Exact ↔ Remaining := by
  constructor
  · exact fun h a b c hs _ => exact_iff_grid.mp h a b c hs
  · intro h
    apply Submission.exact_iff_remaining.mpr
    intro a b c hs hr
    by_cases hb : NewFinite a b c
    · exact hf a b c hs hb
    by_cases hshort : NewShort a b c
    · exact hS a b c hs hshort
    · exact h a b c hs ⟨hr,hb,hshort⟩

structure RequiredRoutes : Prop where
  shortAxis : ∀ a b c, Strict a b c → Residual a b c → c<L a b →
    GridSpan a b c (expected a b c)
  nearAbove : ∀ a b c, Strict a b c → Residual a b c →
    L a b<c → c≤L a b+4 → GridSpan a b c (expected a b c)
  longAxis : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    GridSpan a b c (expected a b c)

theorem exact_iff_routes (hf : FiniteCertificate) (hS : ShortCertificate) : H3Exact ↔ RequiredRoutes := by
  constructor
  · intro he
    have H := (exact_iff_remaining hf hS).mp he
    exact ⟨fun a b c h hr _ => H a b c h hr,
      fun a b c h hr _ _ => H a b c h hr, fun a b c h hr _ => H a b c h hr⟩
  · intro h
    apply (exact_iff_remaining hf hS).mpr
    intro a b c hs hr
    by_cases hl : c<L a b
    · exact h.shortAxis a b c hs hr hl
    by_cases hc : c≤L a b+4
    · exact h.nearAbove a b c hs hr (by have := hr.toResidual.notDiagonal; omega) hc
    · exact h.longAxis a b c hs hr (by omega)

#print axioms exact_iff_remaining
#print axioms exact_iff_routes
end RectangularH3.SubmissionWave7
