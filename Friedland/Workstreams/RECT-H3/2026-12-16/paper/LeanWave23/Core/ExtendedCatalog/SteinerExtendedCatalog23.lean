import SteinerThirteenGate23
import SteinerCyclicAtlas123
import SteinerCyclicAtlas223

namespace RectangularH3.ShortPencil.Steiner

/-- Heads 13, 19, 25, 37, 43, 49, 55, 61. The binary family is a
separate gate and does not need to be recalculated here. -/
def extendedCatalog : List ℕ := [4,6,8,12,14,16,18,20]

theorem extendedCatalog_sound : CatalogSound extendedCatalog := by
  intro s hs
  simp only [extendedCatalog,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,26,⟨thirteen⟩⟩
  · exact ⟨by decide,57,⟨design19⟩⟩
  · exact ⟨by decide,100,⟨design25⟩⟩
  · exact ⟨by decide,222,⟨design37⟩⟩
  · exact ⟨by decide,301,⟨design43⟩⟩
  · exact ⟨by decide,392,⟨design49⟩⟩
  · exact ⟨by decide,495,⟨design55⟩⟩
  · exact ⟨by decide,610,⟨design61⟩⟩

abbrev ExtendedCertified (a b c : ℕ) : Prop := CatalogCertified extendedCatalog a b c

theorem extended_certified_grid {a b c : ℕ} (h : ExtendedCertified a b c) :
    GridSpan a b c (expected a b c) :=
  catalog_certified_grid extendedCatalog_sound h

theorem thirteen_to_extended {a b c : ℕ} (h : ThirteenCertified a b c) :
    ExtendedCertified a b c := by
  have mono (u v w r : ℕ) (h' : CatalogOrientation thirteenCatalog u v w r) :
      CatalogOrientation extendedCatalog u v w r := by
    obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h'
    have e : s=4 := by simpa [thirteenCatalog] using hs
    exact List.any_eq_true.mpr ⟨s,by simp [extendedCatalog,e],h⟩
  rcases h with h|h|h
  · exact Or.inl (mono _ _ _ _ h)
  · exact Or.inr (Or.inl (mono _ _ _ _ h))
  · exact Or.inr (Or.inr (mono _ _ _ _ h))

#print axioms extended_certified_grid
#print axioms thirteen_to_extended
end RectangularH3.ShortPencil.Steiner
