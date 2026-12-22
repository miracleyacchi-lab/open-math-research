import P38BothHitWitness1300

namespace RectangularH3.Backwards107

/-- The new even-wide G9 cut has no second-deficit point.
    Pure Nat calculation in the exact new G9 hit, before any scope cut. -/
theorem g9_even_wide_deficit_gt_second_1300 {a b c : ℕ}
    (h : thirdG9EvenWideHitP371300 a b c) : L a b + 2 < deficit a b c := by
  obtain ⟨u,q,v,t,_,_,ht,_,_,_,_,_,_,_,hFour,hGap,_,_⟩ := h
  let w := L a b - t + 1
  have hw : 0 < w := by dsimp [w]; omega
  have hsmall : L a b + 2 ≤ 2*w := by dsimp [w]; omega
  have ht' : 2<t := by omega
  have hbase : 2*w < t*w := Nat.mul_lt_mul_of_pos_right ht' hw
  have hdef : deficit a b c = t*w := by
    unfold deficit
    change expected a b c + t*w = a*b at hGap
    omega
  rw [hdef]
  exact hsmall.trans_lt hbase

/-- At second deficit, cutting the G9 branch first preserves precisely the
    old endpoint inputs. In particular the old Cap is not replaced by a
    weaker computed cap on the child. -/
theorem g9_first_preserves_second_endpoint_1300 {P : Scope} {a b c : ℕ}
    (he : deficit a b c = L a b + 2) :
    (afterHit P thirdG9EvenWideHitP371300 a b c ∧
        Cap (afterHit P thirdG9EvenWideHitP371300) a b c) ↔
      P a b c ∧ Cap P a b c := by
  constructor
  · intro h
    exact ⟨h.1.1,h.1.2.1⟩
  · rintro ⟨hp,hc⟩
    have hnh : ¬ thirdG9EvenWideHitP371300 a b c := by
      intro h
      have hgt := g9_even_wide_deficit_gt_second_1300 h
      omega
    exact ⟨⟨hp,hc,hnh⟩,cap_afterHit_of_ancestor1300 hc⟩

end RectangularH3.Backwards107
