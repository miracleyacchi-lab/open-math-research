import SmallDeficitPlateau0143
import StrictRankRange0143
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107

theorem small_deficit_rank_budget0225 {a b c : Nat} (hs : Strict a b c)
    (hE : deficit a b c≤3*b) :
    (a-3)*b≤expected a b c ∧ expected a b c<a*b := by
  have ha:=hs.first
  have hab : a*b=(a-3)*b+3*b := by
    rw [←Nat.add_mul]
    congr 1
    omega
  have h := (strict_rank_range0143 hs).2
  unfold deficit at hE
  exact ⟨by omega,h⟩

def smallRankLow0225 (a b r : Nat) : Nat :=
  max (b+1) ((r-1)*L a b/(a*b-r+1)+1)

def smallRankHigh0225 (a b r : Nat) : Nat :=
  min (Upper a b-1) (r*L a b/(a*b-r))

theorem small_deficit_rank_window0225 {Q : Scope} {a b c r : Nat}
    (ha : 4≤a) (hb : a≤b) (hr : 0<r) (hE : r<a*b) :
    (Strict a b c ∧ expected a b c=r ∧ deficit a b c≤3*b ∧ Q a b c) ↔
      ((a-3)*b≤r ∧ smallRankLow0225 a b r≤c ∧ c≤smallRankHigh0225 a b r ∧ Q a b c) := by
  constructor
  · rintro ⟨hs,hc,hdef,hQ⟩
    have hR := (small_deficit_rank_budget0225 hs hdef).1
    obtain ⟨hl,hu⟩ := (small_deficit_plateau_interval0143 hs hr hE).mp hc
    exact ⟨by omega,max_le (by have:=hs.ordered₂; omega) hl,
      le_min (by have:=hs.upper; omega) hu,hQ⟩
  · rintro ⟨hR,hl,hu,hQ⟩
    have hbc : b+1≤c := (le_max_left _ _).trans hl
    have hUc : c≤Upper a b-1 := hu.trans (min_le_left _ _)
    have hs : Strict a b c := ⟨ha,hb,by omega,by omega⟩
    have hc := (small_deficit_plateau_interval0143 hs hr hE).mpr
      ⟨(le_max_right _ _).trans hl, hu.trans (min_le_right _ _)⟩
    have hab : a*b=(a-3)*b+3*b := by
      rw [←Nat.add_mul]
      congr 1
      omega
    have hdef : deficit a b c≤3*b := by unfold deficit; omega
    exact ⟨hs,hc,hdef,hQ⟩

theorem small_deficit_empty_rank_window0225 {a b c r : Nat}
    (hs : Strict a b c) (hc : expected a b c=r) (hdef : deficit a b c≤3*b)
    (hempty : smallRankHigh0225 a b r < smallRankLow0225 a b r) : False := by
  have hR := strict_rank_range0143 hs
  rw [hc] at hR
  obtain ⟨_,hl,hu,_⟩ := (small_deficit_rank_window0225 (Q:=full)
    hs.first hs.ordered₁ hR.1 hR.2).mp ⟨hs,hc,hdef,trivial⟩
  omega

theorem span_at_of_grid0225 {a b c : Nat} (h : Goal a b c) : SpanAt a b c := by
  obtain ⟨x,y,z,hspan⟩ := h
  exact ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ), hspan⟩

/-- Exclusions supply actual geometry or a strict same-rank successor;
    nothing is assumed about the successor's scope membership. -/
def RankStepRecovery0225 (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → ¬P a b c →
    Goal a b c ∨ (c+1<Upper a b ∧ expected a b (c+1)=expected a b c)

theorem rank_step_recovery_full0225 : RankStepRecovery0225 full := by
  intro a b c _ hp
  exact (hp trivial).elim

theorem rank_step_recovery_after_hit0225 {P hit : Scope}
    (hP : RankStepRecovery0225 P) (hHit : Valid hit) :
    RankStepRecovery0225 (afterHit P hit) := by
  intro a b c hs hskip
  by_cases hp : P a b c
  · by_cases hh : hit a b c
    · exact Or.inl (hHit hs hh)
    · have hnc : ¬Cap P a b c := fun hc => hskip ⟨hp,hc,hh⟩
      unfold Cap at hnc
      push Not at hnc
      exact Or.inr ⟨hnc.1,hnc.2.2⟩
  · exact hP a b c hs hp

theorem rank_top_cap_any0225 {a b c r : Nat} (hs : Strict a b c)
    (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) (P : Scope) : Cap P a b c := by
  intro hc1 _ he
  have hb := hs.ordered₂
  have hs1 : Strict a b (c+1) := ⟨hs.first,hs.ordered₁,by omega,hc1⟩
  have hu := ((small_deficit_plateau_interval0143 hs1 hr hE).mp (he.trans hc)).2
  have hle : c+1≤smallRankHigh0225 a b r := le_min (by omega) hu
  omega

theorem grid_from_rank_top_under_cuts0225 {P : Scope} (hP : RankStepRecovery0225 P)
    {a b c r : Nat} (hs : Strict a b c) (hr : 0<r) (hE : r<a*b)
    (hc : expected a b c=r)
    (hG : P a b (smallRankHigh0225 a b r) → Cap P a b (smallRankHigh0225 a b r) →
      GridSpan a b (smallRankHigh0225 a b r) r) : Goal a b c := by
  let top := smallRankHigh0225 a b r
  have ht : c≤top :=
    le_min (by have := hs.upper; omega)
      (((small_deficit_plateau_interval0143 hs hr hE).mp hc).2)
  obtain ⟨_,hsTop,hrTop⟩ := small_deficit_rank_plateau_endpoint0143 hs hr hE hc
  change Strict a b top at hsTop
  change expected a b top=r at hrTop
  have hCap : Cap P a b top := rank_top_cap_any0225 hsTop hr hE hrTop rfl P
  have hFullCap : Cap full a b top := rank_top_cap_any0225 hsTop hr hE hrTop rfl full
  have run (n : Nat) : ∀ d, Strict a b d → expected a b d=r → d+n=top → Goal a b d := by
    induction n with
    | zero =>
      intro d hsd hrd hd
      have hdt : d=top := by omega
      subst d
      by_cases hp : P a b top
      · change GridSpan a b top (expected a b top)
        rw [hrd]
        exact hG hp hCap
      · rcases hP a b top hsd hp with hh | ⟨hu,he⟩
        · exact hh
        · exact (hFullCap hu trivial he).elim
    | succ n ih =>
      intro d hsd hrd hd
      have hb := hsd.ordered₂
      have hu := hsTop.upper
      have hs1 : Strict a b (d+1) := ⟨hsd.first,hsd.ordered₁,by omega,by omega⟩
      obtain ⟨hlo,_⟩ := (small_deficit_plateau_interval0143 hsd hr hE).mp hrd
      obtain ⟨_,hhi⟩ := (small_deficit_plateau_interval0143 hsTop hr hE).mp hrTop
      have hrd1 := (small_deficit_plateau_interval0143 hs1 hr hE).mpr
        ⟨by omega,by omega⟩
      have hspan := span_at_of_grid0225 (ih (d+1) hs1 hrd1 (by omega))
      exact grid_on_smaller_critical_plateau (by omega) (hrd.trans hrd1.symm) hspan
  exact run (top-c) c hs hc (by omega)

#print axioms small_deficit_rank_budget0225
#print axioms small_deficit_rank_window0225
#print axioms small_deficit_empty_rank_window0225
#print axioms span_at_of_grid0225
#print axioms rank_step_recovery_full0225
#print axioms rank_step_recovery_after_hit0225
#print axioms rank_top_cap_any0225
#print axioms grid_from_rank_top_under_cuts0225
end RectangularH3.Backwards107
