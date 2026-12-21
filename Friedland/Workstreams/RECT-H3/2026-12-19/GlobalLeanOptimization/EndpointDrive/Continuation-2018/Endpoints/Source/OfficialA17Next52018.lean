import OfficialAfterHigherStaticBudget2018
import ThirdWingThinA17Part05
import A17NextLive52018

namespace RectangularH3.Backwards107

def wingA17Next5Hit2018 : Scope := fun a b c => a=17 ∧ 58≤b ∧ b≤60 ∧ c=b+18

theorem valid_wing_a17_next5_2018 : Valid wingA17Next5Hit2018 := by
  intro a b c _hs h
  obtain ⟨rfl,hl,hu,rfl⟩ := h
  have hb : b = 58 ∨ b = 59 ∨ b = 60 := by omega
  rcases hb with rfl | rfl | rfl
  · exact EarlyTransport46.wing_thin_17_58_actual
  · exact EarlyTransport46.wing_thin_17_59_actual
  · exact EarlyTransport46.wing_thin_17_60_actual

abbrev scopeAfterA17Next52018 := afterHit scopeAfterHigherStaticBudget2018 wingA17Next5Hit2018

theorem official_after_a17_next5_2018 : H3Exact ↔ Ends scopeAfterA17Next52018 :=
  official_after_higher_static_budget_2018.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_wing_a17_next5_2018)).trans all_iff_ends)

theorem wing_17_58_live_after_static_2018 :
    scopeAfterHigherStaticBudget2018 17 58 76 ∧
      Cap scopeAfterHigherStaticBudget2018 17 58 76 := by
  obtain ⟨hp,hc⟩ := wing_17_58_live2018
  have hn : ¬higherStaticBudgetHit2018 17 58 76 := by
    rintro ⟨k,n,B,_,_,_,_,_,_,_,_,_,he,_,_⟩
    exact (by decide : ¬(deficit 17 58 76 ≤ 2 * L 17 58)) he
  exact ⟨⟨hp,hc,hn⟩,fun hu hp' => hc hu hp'.1⟩

#print axioms wing_17_58_live_after_static_2018
theorem wing_17_59_live_after_static_2018 :
    scopeAfterHigherStaticBudget2018 17 59 77 ∧
      Cap scopeAfterHigherStaticBudget2018 17 59 77 := by
  obtain ⟨hp,hc⟩ := wing_17_59_live2018
  have hn : ¬higherStaticBudgetHit2018 17 59 77 := by
    rintro ⟨k,n,B,_,_,_,_,_,_,_,_,_,he,_,_⟩
    exact (by decide : ¬(deficit 17 59 77 ≤ 2 * L 17 59)) he
  exact ⟨⟨hp,hc,hn⟩,fun hu hp' => hc hu hp'.1⟩

#print axioms wing_17_59_live_after_static_2018
theorem wing_17_60_live_after_static_2018 :
    scopeAfterHigherStaticBudget2018 17 60 78 ∧
      Cap scopeAfterHigherStaticBudget2018 17 60 78 := by
  obtain ⟨hp,hc⟩ := wing_17_60_live2018
  have hn : ¬higherStaticBudgetHit2018 17 60 78 := by
    rintro ⟨k,n,B,_,_,_,_,_,_,_,_,_,he,_,_⟩
    exact (by decide : ¬(deficit 17 60 78 ≤ 2 * L 17 60)) he
  exact ⟨⟨hp,hc,hn⟩,fun hu hp' => hc hu hp'.1⟩

#print axioms wing_17_60_live_after_static_2018

#print axioms valid_wing_a17_next5_2018
#print axioms official_after_a17_next5_2018
end RectangularH3.Backwards107
