import ShortSevenOutside
import Seven39Orbit

namespace RectangularH3.G59
open ShortPlateau

/-- The checked 39-by-40 block closes the full odd gap-one ray, not just the seed. -/
theorem seven_odd_gap_one {b : ℕ} (hb : 7≤b) (ho : b%2=1) :
    GridSpan 7 b (b+1) (expected 7 b (b+1)) := by
  apply all_widths_direct_bounded (by decide : 1+2<7) hb
  · intro e t he hep ht hs
    dsimp only
    intro hw hr
    let v := exactStart 7 1 e t
    change v≤b at hw
    have hpar : v%2=1 := by dsimp [v,exactStart]; omega
    change expected 7 v (v+1) =
      t+7*firstTick (7*D 7 1*J 7 1) (2*e+J 7 1) (ShortPlateau.slope 7 e 1 t).toNat at hr
    change SpanAt 7 v (v+1)
    rcases seed_seven_bound (by decide : 0<1) (by decide : 1+2<7) he ht hs hr with h8 | hs'
    · have hS := short_strict_of_gap (by decide : 4≤7)
        (exactStart_ge (e:=e) (u:=1) (t:=t) (by omega)) (by decide : 0<1) (by decide : 1+2<7)
      exact complex_of_grid (grid_through_eight 7 _ _ hS h8)
    change (v,1)∈seedSevenList at hs'
    simp only [seedSevenList,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hs'
    apply complex_of_grid
    rcases hs' with ⟨h, _⟩|⟨_, h⟩|⟨_, h⟩|⟨h, _⟩|⟨_, h⟩|⟨_, h⟩|⟨_, h⟩|⟨h, _⟩|⟨_, h⟩
    · rw [h]; exact QuotientBinary.seed_7_11_12
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [h]; exact Seven39Orbit.seven_39_40_orbit
    · omega
  · intro w hw hr hs
    unfold SpanAt
    rw [hr,show w+2+1=w+1+2 by omega]
    exact short_width_two (by decide) hw (by omega) (by omega) hs

/-- The remaining even ray is the only open part of the short first-axes 4--7. -/
theorem short_first_le_seven_off_even_tail {a b c : ℕ} (h : Strict a b c)
    (ha : a≤7) (hc : c≤L a b) (hTail : a=7 → ¬ (70≤b ∧ b%2=0 ∧ c-b=2)) :
    GridSpan a b c (expected a b c) := by
  by_cases hodd : a=7 ∧ 39≤b ∧ b%2=1 ∧ c-b=1
  · rcases hodd with ⟨rfl,h39,hp,hg⟩
    have he : c=b+1 := by have := h.ordered₂; omega
    rw [he]
    exact seven_odd_gap_one (by omega) hp
  · apply short_first_le_seven_off_two_tails h ha hc
    intro h7 ht
    rcases ht with h1 | h2
    · exact hodd ⟨h7,h1⟩
    · exact hTail h7 h2

abbrev AllShortFirstLeSeven : Prop :=
  ∀ a b c, Strict a b c → a≤7 → c≤L a b → GridSpan a b c (expected a b c)

/-- The one residual strict seed is necessary and sufficient for the whole short block. -/
theorem short_first_le_seven_iff_seed70 :
    AllShortFirstLeSeven ↔ GridSpan 7 70 72 240 := by
  constructor
  · intro h
    exact h 7 70 72 ⟨by decide,by decide,by decide,by decide⟩ (by decide) (by decide)
  · intro h a b c hs ha hc
    exact short_first_le_seven_of_two_perfect_seeds Seven39Orbit.seven_39_40_orbit h hs ha hc

#print axioms seven_odd_gap_one
#print axioms short_first_le_seven_off_even_tail
#print axioms short_first_le_seven_iff_seed70
end RectangularH3.G59
