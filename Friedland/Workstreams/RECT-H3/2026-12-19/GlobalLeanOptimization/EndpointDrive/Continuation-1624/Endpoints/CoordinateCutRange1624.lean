import OfficialAfterA17FifthD9AndD71104
import CoordinateEndpointRanks1552

namespace RectangularH3.Backwards107

private theorem current_cap_full_1624 {a b c : ℕ}
    (h : scopeAfterA17FifthD9AndD71104 a b c) : Cap full a b c := by
  repeat' first | exact h.2.1 | replace h := h.1

theorem band_coordinate_cut_only_endpoint_1624 {c : ℕ}
    (h : scopeAfterA17FifthD9AndD71104 13 13 c)
    (hl : 92 ≤ c) (hu : c ≤ 95) : c = 95 := by
  by_contra hne
  have hs : c+1 ≤ 95 := by omega
  have hbound : c+1 < Upper 13 13 := by norm_num [Upper]; omega
  have heq := (band_coordinate_rank_iff_1552 c).mpr ⟨hl,hu⟩
  have hstep := (band_coordinate_rank_iff_1552 (c+1)).mpr ⟨by omega,hs⟩
  exact (current_cap_full_1624 h) hbound trivial (hstep.trans heq.symm)

theorem d8_coordinate_cut_only_endpoint_1624 {c : ℕ}
    (h : scopeAfterA17FifthD9AndD71104 13 38 c)
    (hl : 369 ≤ c) (hu : c ≤ 375) : c = 375 := by
  by_contra hne
  have hs : c+1 ≤ 375 := by omega
  have hbound : c+1 < Upper 13 38 := by norm_num [Upper]; omega
  have heq := (d8_coordinate_rank_iff_1552 c).mpr ⟨hl,hu⟩
  have hstep := (d8_coordinate_rank_iff_1552 (c+1)).mpr ⟨by omega,hs⟩
  exact (current_cap_full_1624 h) hbound trivial (hstep.trans heq.symm)

#print axioms band_coordinate_cut_only_endpoint_1624
#print axioms d8_coordinate_cut_only_endpoint_1624
end RectangularH3.Backwards107
