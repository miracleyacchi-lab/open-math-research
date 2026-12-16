import Mathlib.Topology.Maps.Proper.Basic

namespace RectangularH3.Contact

/-- Excluding all normalized candidates is an open test provided the
candidate space is compact and incidence is closed. -/
theorem excludes_compact_isOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (P : X → Y → Prop)
    (closed : IsClosed {p : X × Y | P p.1 p.2}) :
    IsOpen {x : X | ∀ y, ¬ P x y} := by
  have hc : IsClosed (Prod.fst '' {p : X × Y | P p.1 p.2}) :=
    isClosedMap_fst_of_compactSpace _ closed
  convert hc.isOpen_compl using 1
  ext x
  change (∀ y, ¬ P x y) ↔ ¬ x ∈ Prod.fst '' {p : X × Y | P p.1 p.2}
  constructor
  · rintro h ⟨⟨z,y⟩,hp,rfl⟩
    exact h y hp
  · intro h y hy
    exact h ⟨(x,y),hy,rfl⟩

#print axioms excludes_compact_isOpen
end RectangularH3.Contact
