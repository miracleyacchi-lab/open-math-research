import SmallDeficitExactE0258

namespace RectangularH3.Backwards107

/-- Identify the strict-domain clamps in the already accepted rank-window
    formulas. The hypotheses refer to a nonempty window via its actual c. -/
theorem rank_window_saturation0258 {a b c : Nat} (hs : Strict a b c) :
    let r := expected a b c
    (smallRankHigh0225 a b r=Upper a b-1 ↔ deficit a b c=L a b) ∧
    (smallRankLow0225 a b r=b+1 ↔
      deficit a b c=a*b*L a b/(L a b+(b+1))) := by
  let r := expected a b c
  let top := Upper a b-1
  let low := b+1
  have hRange : 0<r ∧ r<a*b := strict_rank_range0143 hs
  have hTop : Strict a b top := strict_ceiling0258 hs.first hs.ordered₁
  have hLow : Strict a b low := ⟨hs.first,hs.ordered₁,by dsimp [low]; omega,by
    have hbc := hs.ordered₂; have hcu := hs.upper; dsimp [low]; omega⟩
  have hTopE : deficit a b top=L a b := deficit_at_strict_ceiling0258 hs.first hs.ordered₁
  have hLowE : deficit a b low=a*b*L a b/(L a b+(b+1)) := deficit_eq_floor0258 hLow
  obtain ⟨hlo,hhi⟩ := (small_deficit_plateau_interval0143 hs hRange.1 hRange.2).mp (rfl : expected a b c=r)
  change (smallRankHigh0225 a b r=top ↔ _) ∧ (smallRankLow0225 a b r=low ↔ _)
  constructor
  · constructor
    · intro h
      obtain ⟨_,_,he⟩ := small_deficit_rank_plateau_endpoint0143 hs hRange.1 hRange.2 (rfl : expected a b c=r)
      change expected a b (smallRankHigh0225 a b r)=r at he
      rw [h] at he
      unfold deficit at hTopE ⊢
      rwa [he] at hTopE
    · intro he
      have hrTop : expected a b top=r := by
        have hh := (strict_rank_range0143 hTop).2
        unfold deficit at he hTopE
        omega
      have hhi' := ((small_deficit_plateau_interval0143 hTop hRange.1 hRange.2).mp hrTop).2
      exact min_eq_left hhi'
  · constructor
    · intro h
      have hLo' : (r-1)*L a b/(a*b-r+1)+1≤low := h ▸ le_max_right _ _
      have hbc := hs.ordered₂
      have hrLow := (small_deficit_plateau_interval0143 hLow hRange.1 hRange.2).mpr ⟨hLo',le_trans (by dsimp [low];omega) hhi⟩
      unfold deficit at hLowE ⊢
      rwa [hrLow] at hLowE
    · intro he
      have hrLow : expected a b low=r := by
        have hh := (strict_rank_range0143 hLow).2
        unfold deficit at he hLowE
        omega
      have hlo' := ((small_deficit_plateau_interval0143 hLow hRange.1 hRange.2).mp hrLow).1
      exact max_eq_left hlo'

#print axioms rank_window_saturation0258
end RectangularH3.Backwards107
