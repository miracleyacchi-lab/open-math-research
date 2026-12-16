import OneTailPlan
import TailPlusThirdGap
import A4ManyRank

namespace RectangularH3.OneSided.Many.Unary
noncomputable section

theorem room_one {m n : ℕ} (hn : 0<n)
    (h : m*(m+4)<2*((m+2)*n+1)+m+4) : m≤2*n := by
  by_contra! hh
  have hq : 2*n+1≤m := by omega
  have ht := Nat.mul_le_mul_right (m+2) hq
  have hm : 3≤m := by omega
  nlinarith

/-- The one-coordinate extension applies to every positive number of colours
at the actual critical rank in this budget regime. -/
theorem long_gap_offset_one (b m : ℕ) (hb : 4≤b) (hm : 0<m)
    (hd : m+2 ∣ b-1) (h : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  rw [(long_rank_iff b m hb).mpr h]
  obtain ⟨n,hn⟩ := hd
  have hpos : 0<n := by
    by_contra! hu
    rw [show n=0 from by omega,mul_zero] at hn
    omega
  have he : b=(m+2)*n+1 := by omega
  rw [he] at h
  let _ : NeZero m := ⟨hm.ne'⟩
  exact one_tail hm hpos (room_one hpos h) he

theorem third_gap_one_from_eleven (b : ℕ) (hb : 11≤b) (hd : b%5=1) :
    GridSpan 4 b (b+5) (expected 4 b (b+5)) := by
  change GridSpan 4 b (b+3+2) (expected 4 b (b+3+2))
  apply long_gap_offset_one b 3 (by omega) (by decide)
  · omega
  · omega

theorem third_gap_all {b : ℕ} (hs : Strict 4 b (b+5)) :
    GridSpan 4 b (b+5) (expected 4 b (b+5)) := by
  by_cases hb : b%5=1 ∧ 11≤b
  · exact third_gap_one_from_eleven b hb.2 hb.1
  · have h₁ := hs.ordered₁
    exact TailPlus.third_gap_new_scope hs (by omega)

def CoversThirdGap (a b c : ℕ) : Prop := a=4 ∧ c=b+5

theorem covers_third_gap_grid {a b c : ℕ} (hs : Strict a b c) (h : CoversThirdGap a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨rfl,rfl⟩
  exact third_gap_all hs

#print axioms long_gap_offset_one
#print axioms third_gap_one_from_eleven
#print axioms third_gap_all
#print axioms covers_third_gap_grid
end
end RectangularH3.OneSided.Many.Unary
