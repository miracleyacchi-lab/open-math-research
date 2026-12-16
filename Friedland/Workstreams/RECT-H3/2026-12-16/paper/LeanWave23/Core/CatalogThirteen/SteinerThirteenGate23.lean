import SteinerCatalog23
import PencilSteinerThirteen

namespace RectangularH3.ShortPencil.Steiner

def thirteenCatalog : List ℕ := [4]

theorem thirteenCatalog_sound : CatalogSound thirteenCatalog := by
  intro s h
  have e : s=4 := by simpa [thirteenCatalog] using h
  subst s
  exact ⟨by decide,26,⟨thirteen⟩⟩

abbrev ThirteenCertified (a b c : ℕ) : Prop := CatalogCertified thirteenCatalog a b c

theorem thirteen_certified_grid {a b c : ℕ} (h : ThirteenCertified a b c) :
    GridSpan a b c (expected a b c) :=
  catalog_certified_grid thirteenCatalog_sound h

#print axioms thirteen_certified_grid
end RectangularH3.ShortPencil.Steiner
