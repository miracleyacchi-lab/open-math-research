import OfficialAfterP38AllWideG91818
import Band91Centered157LiveP381818

namespace RectangularH3.Backwards107

private theorem no_band91_g9_gap1818 (t : Nat) (ht : 6 ≤ t) (ha : 2*t+1 ≤ 13)
    (hg : expected 13 13 91 + t*(L 13 13-t+1) = 13*13) : False := by
  have h : t=6 := by omega
  subst t
  have hr : expected 13 13 91 = 134 := by decide +kernel
  norm_num [hr,L] at hg

private theorem no_centered157_g9_gap1818 (t : Nat) (ht : 6 ≤ t) (ha : 2*t+1 ≤ 25)
    (hg : expected 25 76 157 + t*(L 25 76-t+1) = 25*76) : False := by
  have hr : expected 25 76 157 = 1166 := by decide +kernel
  have h : t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 := by omega
  rcases h with h|h|h|h|h|h|h <;> subst t <;> norm_num [hr,L] at hg

private theorem no_band91_even1818 : ¬ thirdG9EvenWideHitP371300 13 13 91 := by
  rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,hg,_⟩
  exact no_band91_g9_gap1818 t ht ha hg

private theorem no_band91_odd1818 : ¬ thirdG9OddWideHit1444 13 13 91 := by
  rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,hg,_⟩
  exact no_band91_g9_gap1818 t ht ha hg

private theorem no_band91_mixed1818 : ¬ thirdG9MixedHit1702 13 13 91 := by
  rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,hg,_⟩
  exact no_band91_g9_gap1818 t ht ha hg

private theorem no_centered157_even1818 : ¬ thirdG9EvenWideHitP371300 25 76 157 := by
  rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,hg,_⟩
  exact no_centered157_g9_gap1818 t ht ha hg

private theorem no_centered157_odd1818 : ¬ thirdG9OddWideHit1444 25 76 157 := by
  rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,hg,_⟩
  exact no_centered157_g9_gap1818 t ht ha hg

private theorem no_centered157_mixed1818 : ¬ thirdG9MixedHit1702 25 76 157 := by
  rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,hg,_⟩
  exact no_centered157_g9_gap1818 t ht ha hg

theorem band91_live_after_p38_wide_g9_1818 :
    Strict 13 13 91 ∧ scopeAfterP38AllWideG91818 13 13 91 ∧
    Cap scopeAfterP38AllWideG91818 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_actual_p38_1818
  have hcap (P : Scope) : Cap P 13 13 91 := fun _ _ => by decide +kernel
  exact ⟨hs,⟨⟨⟨hp,hc,no_band91_even1818⟩,hcap _,no_band91_odd1818⟩,
    hcap _,no_band91_mixed1818⟩,hcap _⟩

theorem centered157_live_after_p38_wide_g9_1818 :
    Strict 25 76 157 ∧ scopeAfterP38AllWideG91818 25 76 157 ∧
    Cap scopeAfterP38AllWideG91818 25 76 157 := by
  obtain ⟨hs,hp,hc⟩ := centered157_live_actual_p38_1818
  have hcap (P : Scope) : Cap P 25 76 157 := fun _ _ => by decide +kernel
  exact ⟨hs,⟨⟨⟨hp,hc,no_centered157_even1818⟩,hcap _,no_centered157_odd1818⟩,
    hcap _,no_centered157_mixed1818⟩,hcap _⟩

#print axioms band91_live_after_p38_wide_g9_1818
#print axioms centered157_live_after_p38_wide_g9_1818
end RectangularH3.Backwards107
