import P32GlobalRankTop0450
import SmallDeficitFiveWindow0258
import SmallDeficitFirstFour0258
import SmallDeficitLowerClamp0258

namespace RectangularH3.Backwards107

theorem no_five_bottom_p32_0450 {b c : ℕ}
    (hb : 10≤b) (hc : c=b+1) : ¬scopeAfterEvenFiveBottom0450 5 b c := by
  intro h
  let m := b/2
  have hm : 5≤m := by dsimp [m]; omega
  have hpar : b%2=0 ∨ b%2=1 := by omega
  rcases hpar with he|ho
  · have hbe : b=2*m := by dsimp [m]; omega
    exact h.2.2 ⟨m,hm,rfl,hbe,by omega⟩
  · have hbo : b=2*m+1 := by dsimp [m]; omega
    exact h.1.2.2 ⟨m,hm,rfl,hbo,by omega⟩

/-- Hence the lower-clamped small-deficit plateau cannot survive at either
    first axis for b≥10. a=4 uses the already accepted original Spare cut. -/
theorem no_lower_clamp_small_deficit_p32_0450 {a b c : ℕ}
    (hs : Strict a b c) (hSmall : deficit a b c≤3*b)
    (hTop : c=smallRankHigh0225 a b (expected a b c))
    (hLo : smallRankLow0225 a b (expected a b c)=b+1)
    (hb : 10≤b) : ¬scopeAfterEvenFiveBottom0450 a b c := by
  have ha := small_deficit_lower_clamped_first_axes0258 hs hSmall hLo
  have ha45 : a=4 ∨ a=5 := by have := hs.first; omega
  rcases ha45 with rfl|rfl
  · intro hp
    have hh := small_deficit_four_lower_spare_hit0258 hs hLo
    have hr := strict_rank_range0143 hs
    have hc := rank_top_cap_any0225 hs hr.1 hr.2 rfl hTop scopeAfterEvenFiveBottom0450
    have hn := (p32_rank_top_scope_exact0450 hs hr.1 hr.2 rfl hTop).mp ⟨hp,hc⟩
    have hm : allPencilSpareHit0243 ∈ p32OrderedHits0450 := by
      unfold p32OrderedHits0450 p31OrderedHits0411 p30OrderedHits0411 p29OrderedHits0338 p28OrderedHits0338 p27OrderedHits0338
      simp only [List.mem_append,List.mem_singleton]
      left; left; left; left; left; left
      unfold p26OrderedHits0258
      repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
    exact hn _ hm hh
  · exact no_five_bottom_p32_0450 hb (five_lower_clamp_singleton0258 hs hLo)

#print axioms no_five_bottom_p32_0450
#print axioms no_lower_clamp_small_deficit_p32_0450
end RectangularH3.Backwards107
