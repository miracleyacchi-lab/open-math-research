import P31GlobalRankTop0411
import P29TopSpareResidue0411
import SmallDeficitMatching0258
import SmallDeficitSaturation0258
import SmallDeficitSpareSlack0258

namespace RectangularH3.Backwards107

/-- No surviving true rank-top of the small-deficit leaf is a whole
    multiple of L. This consumes the old actual Matching Valid. -/
theorem p31_small_deficit_unsaturated0450 {a b c : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hp : scopeAfterOddFiveBottom0411 a b c) (hd : deficit a b c≤3*b) :
    ∃ s : ℕ, 0<s ∧ s<L a b ∧
      (deficit a b c=L a b+s ∨ deficit a b c=2*L a b+s) := by
  have hL : 0<L a b := by unfold L; have := hs.first; omega
  have hR := strict_rank_range0143 hs
  have hc := rank_top_cap_any0225 hs hR.1 hR.2 rfl htop scopeAfterOddFiveBottom0411
  have hn := (p31_rank_top_scope_exact0411 hs hR.1 hR.2 rfl htop).mp ⟨hp,hc⟩
  have hmem : allBoundaryMatchingHit0702 ∈ p31OrderedHits0411 := by
    unfold p31OrderedHits0411 p30OrderedHits0411 p29OrderedHits0338 p28OrderedHits0338 p27OrderedHits0338
    simp only [List.mem_append,List.mem_singleton]
    left; left; left; left; left
    unfold p26OrderedHits0258
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  have hno : ∀ t : ℕ, deficit a b c≠t*L a b := by
    intro t he
    exact hn _ hmem (matching_hit_small_deficit_multiple0258 hs hd he)
  have hlow := (deficit_strict_range0258 hs).1
  have hbL : b+2≤L a b := by unfold L; have := hs.first; omega
  have h3 : deficit a b c<3*L a b := by omega
  have h1 := hno 1
  have h2 := hno 2
  simp only [one_mul] at h1
  by_cases he : deficit a b c<2*L a b
  · exact ⟨deficit a b c-L a b,by omega,by omega,.inl (by omega)⟩
  · exact ⟨deficit a b c-2*L a b,by omega,by omega,.inr (by omega)⟩

/-- Exact residual arithmetic for the unsaturated small-deficit leaf.
    No old active-gate density condition is imposed. -/
theorem p31_small_deficit_exact_arithmetic0450 {a b c : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hp : scopeAfterOddFiveBottom0411 a b c) (hd : deficit a b c≤3*b) :
    (∃ s : ℕ, 0<s ∧ s<L a b ∧
      (deficit a b c=L a b+s ∨ deficit a b c=2*L a b+s)) ∧
    c=expected a b c*L a b/deficit a b c ∧
    (expected a b c*L a b)%deficit a b c < (expected a b c%a)*L b c ∧
    (expected a b c*L a b)%deficit a b c < (expected a b c%b)*L a c ∧
    0<deficit a b c%a ∧ 0<deficit a b c%b := by
  have hh := p31_small_deficit_unsaturated0450 hs htop hp hd
  have he : deficit a b c≠L a b := by
    obtain ⟨s,hs,hLs,h|h⟩ := hh <;> omega
  have hcap : smallRankHigh0225 a b (expected a b c)≠Upper a b-1 :=
    fun h => he ((rank_window_saturation0258 hs).1.mp h)
  have htop' : c=expected a b c*L a b/deficit a b c := by
    unfold smallRankHigh0225 at htop hcap
    change c=min (Upper a b-1) (expected a b c*L a b/deficit a b c) at htop
    change min (Upper a b-1) (expected a b c*L a b/deficit a b c)≠Upper a b-1 at hcap
    by_cases h : Upper a b-1≤expected a b c*L a b/deficit a b c
    · exact (hcap (min_eq_left h)).elim
    · rwa [min_eq_right (by omega)] at htop
  exact ⟨hh,htop',p29_top_spare_residue_strict0411 hs htop hp.1.1 he⟩

#print axioms p31_small_deficit_unsaturated0450
#print axioms p31_small_deficit_exact_arithmetic0450
end RectangularH3.Backwards107
