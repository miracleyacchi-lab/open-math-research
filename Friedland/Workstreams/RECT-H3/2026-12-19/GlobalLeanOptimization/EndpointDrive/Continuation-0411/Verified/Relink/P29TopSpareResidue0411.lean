import P29GlobalRankTop0338
import SmallDeficitSpareAxes0338

namespace RectangularH3.Backwards107

/-- The actual latest rank-top residual cannot satisfy either of the
accepted genuine Spare tests. This is an exclusion from existing cuts. -/
theorem p29_top_spare_residue_strict0411 {a b c : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hp : scopeAfterActiveShift0338 a b c) (hUnsat : deficit a b c≠L a b) :
    (expected a b c*L a b)%deficit a b c < (expected a b c%a)*L b c ∧
    (expected a b c*L a b)%deficit a b c < (expected a b c%b)*L a c ∧
      0<deficit a b c%a ∧ 0<deficit a b c%b := by
  have hr := strict_rank_range0143 hs
  have hc := rank_top_cap_any0225 hs hr.1 hr.2 rfl htop scopeAfterActiveShift0338
  have hn := (p29_rank_top_scope_exact0338 hs hr.1 hr.2 rfl htop).mp ⟨hp,hc⟩
  have hmem : allPencilSpareHit0243 ∈ p29OrderedHits0338 := by
    unfold p29OrderedHits0338 p28OrderedHits0338 p27OrderedHits0338
    simp only [List.mem_append,List.mem_singleton]
    left
    left
    left
    unfold p26OrderedHits0258
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  have hno := hn _ hmem
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! he
    exact hno (Or.inr ((spare_top_axes_iff0338 hs htop hUnsat).mpr (.inl he)))
  · by_contra! he
    exact hno (Or.inr ((spare_top_axes_iff0338 hs htop hUnsat).mpr (.inr he)))
  · by_contra! he
    exact hno (spare_hit_deficit_divisor0338 hs (.inl (by omega)))
  · by_contra! he
    exact hno (spare_hit_deficit_divisor0338 hs (.inr (by omega)))

#print axioms p29_top_spare_residue_strict0411
end RectangularH3.Backwards107
