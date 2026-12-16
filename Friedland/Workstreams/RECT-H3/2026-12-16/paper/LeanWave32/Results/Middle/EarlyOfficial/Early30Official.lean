import MiddleEndpoint29
import Early30Point
import Early30Registry

namespace RectangularH3.Middle29.Early

theorem grid_except {a b c : ℕ} (w : Wing a b) (h : Strict a b c)
    (he : c ≤ L a b + 4) (notListed : (a,b,c) ∉ outstanding) :
    GridSpan a b c (expected a b c) :=
  (point_or_list w h he (fun {_} hz => complete_registry w.1 w.2.1 hz)).resolve_right notListed

theorem early_iff_list : AllEarly ↔ Remaining := by
  constructor
  · intro g a b c hk
    obtain ⟨w,h,he⟩ := of_literal hk
    exact g a b c w h he
  intro hs a b c w h he
  exact (point_or_list w h he (fun {_} hz => complete_registry w.1 w.2.1 hz)).elim id (hs a b c)

/-- This is an equivalence, not a proof of the retained obligations. -/
theorem official_iff_list :
    H3Exact ↔ Remaining ∧ (∀ a b, Wing a b → DeficitEnds a b) ∧
      (∀ a b, ¬ Wing a b → ∀ c, Strict a b c → GridSpan a b c (expected a b c)) := by
  constructor
  · intro h
    have p := official_iff_endpoints.mp h
    exact ⟨early_iff_list.mp (fun a b c _ hs _ => exact_iff_grid.mp h a b c hs),
      fun a b w => (p.1 a b w).2,p.2⟩
  rintro ⟨h,hi,ho⟩
  exact official_iff_endpoints.mpr
    ⟨fun a b w => ⟨fun c hs he _ _ => early_iff_list.mpr h a b c w hs he,hi a b w⟩,ho⟩

#print axioms grid_except
#print axioms early_iff_list
#print axioms official_iff_list
end RectangularH3.Middle29.Early
