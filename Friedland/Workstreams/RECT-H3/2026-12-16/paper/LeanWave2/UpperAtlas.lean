import PlateauEndpoint

/-!
# Endpoint interface for the two finite upper catalogues

The certified endpoint sees the same deficit as the original format and
still lies above the lower cutoff. This is verified for symbolic parameters,
not by re-running the catalogue selector over every third-axis dimension.
-/
namespace RectangularH3

def topStrict (a b r : Nat) : Nat :=
  plateauTop a b r (Upper a b - 1)

/-- Restriction of one mathematical catalogue to its endpoint formats.
The certificate argument is supplied by a later geometric/checker module. -/
theorem upper_atlas_grid_of_endpoints {a b c : Nat} (h : Strict a b c)
    (hhigh : 2 * L a b ≤ c + 5) (hdef : 3*b < deficit a b c)
    (hcert : ∀ r : Nat, 0 < r → r < a*b →
      let top := topStrict a b r
      Strict a b top → expected a b top = r →
      2 * L a b ≤ top + 5 → 3*b < a*b-r → GridSpan a b top r) :
    GridSpan a b c (expected a b c) := by
  have hu := h.upper
  have hcap : c ≤ Upper a b - 1 := by omega
  have hup : Upper a b - 1 < Upper a b := by omega
  obtain ⟨hlo,_,he,_⟩ := plateauTop_spec h hcap
  have hdf : 3*b < a*b-expected a b c := hdef
  obtain ⟨hr,hn⟩ := expected_pos_lt_product h
  let r := expected a b c
  let top := topStrict a b r
  have htop : Strict a b top := strict_plateauTop_of_cap h hcap hup
  have hinc : c ≤ top := hlo
  have hhigh' : 2 * L a b ≤ top + 5 := hhigh.trans (Nat.add_le_add_right hinc 5)
  have hgrid := hcert r hr hn htop he hhigh' hdf
  apply grid_from_plateauTop h hcap
  change SpanAt a b top
  unfold SpanAt
  rw [show expected a b top = r from he]
  exact complex_of_grid hgrid

#print axioms upper_atlas_grid_of_endpoints

end RectangularH3
