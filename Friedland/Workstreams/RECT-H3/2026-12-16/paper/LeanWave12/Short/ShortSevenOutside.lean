import ShortSevenWithMatching
import ShortBoundedWidth

namespace RectangularH3.G59
open ShortPlateau

def sevenPendingTails (b u : ℕ) : Prop :=
  (39≤b ∧ b%2=1 ∧ u=1) ∨ (70≤b ∧ b%2=0 ∧ u=2)

/-- The two remaining fixed seeds can only affect these two explicit
parity tails. Outside them this is a fully unconditional grid theorem. -/
theorem short_first_le_seven_off_two_tails {a b c : ℕ} (h : Strict a b c)
    (ha : a≤7) (hc : c≤L a b) (hTail : a=7 → ¬ sevenPendingTails b (c-b)) :
    GridSpan a b c (expected a b c) := by
  by_cases h7 : a=7
  · have hSafe := hTail h7
    subst a
    by_cases hd : c=L 7 b
    · exact ShortJoint.diagonal_all (by decide) (by have := h.ordered₁; omega) hd
    let u := c-b
    have hu : 0<u := by have := h.ordered₂; dsimp [u]; omega
    have hg : u+2<7 := by
      have := h.ordered₁
      have := h.ordered₂
      unfold L at hc hd
      dsimp [u]
      omega
    have hC : c=b+u := by have := h.ordered₂; dsimp [u]; omega
    rw [hC]
    apply all_widths_direct_bounded hg h.ordered₁
    · intro e t he hep ht hs
      dsimp only
      intro hw hR
      change exactStart 7 u e t ≤ b at hw
      change expected 7 (exactStart 7 u e t) (exactStart 7 u e t+u) =
        t+7*firstTick (7*D 7 u*J 7 u) (2*e+J 7 u) (ShortPlateau.slope 7 e u t).toNat at hR
      have hpar : exactStart 7 u e t % 2 = b % 2 := by unfold exactStart; omega
      let v := exactStart 7 u e t
      change SpanAt 7 v (v+u)
      rcases seed_seven_bound hu hg he ht hs hR with h8 | hlist
      · have hS := short_strict_of_gap (by decide : 4≤7)
          (exactStart_ge (e:=e) (u:=u) (t:=t) (by omega)) hu hg
        exact complex_of_grid (grid_through_eight 7 _ _ hS h8)
      change (v,u)∈seedSevenList at hlist
      change v≤b at hw
      change v%2=b%2 at hpar
      change ¬ sevenPendingTails b u at hSafe
      simp only [seedSevenList,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hlist
      apply complex_of_grid
      rcases hlist with ⟨hv,hu'⟩|⟨hv,hu'⟩|⟨hv,hu'⟩|⟨hv,hu'⟩|⟨hv,hu'⟩|
        ⟨hv,hu'⟩|⟨hv,hu'⟩|⟨hv,hu'⟩|⟨hv,hu'⟩
      · rw [hv,hu']
        exact QuotientBinary.seed_7_11_12
      · rw [hv,hu']
        exact QuotientBinary.seed_7_11_14
      · rw [hv,hu']
        exact QuotientBinary.seed_7_12_14
      · rw [hv,hu']
        exact seven_matching_route 18 19 57 (by decide) (by decide) (by decide) (by decide)
      · rw [hv,hu']
        exact seven_matching_route 21 23 69 (by decide) (by decide) (by decide) (by decide)
      · rw [hv,hu']
        exact seven_matching_route 24 27 81 (by decide) (by decide) (by decide) (by decide)
      · rw [hv,hu']
        exact seven_matching_route 27 31 93 (by decide) (by decide) (by decide) (by decide)
      · exact (hSafe (Or.inl ⟨by omega,by omega,hu'⟩)).elim
      · exact (hSafe (Or.inr ⟨by omega,by omega,hu'⟩)).elim
    · intro w hw hs hp
      unfold SpanAt
      rw [hs,show w+2+u=w+u+2 by omega]
      exact short_width_two (by decide) hw (by omega) (by omega) hp
  · exact short_grid_first_le_six h (by omega) hc

#print axioms short_first_le_seven_off_two_tails
end RectangularH3.G59
