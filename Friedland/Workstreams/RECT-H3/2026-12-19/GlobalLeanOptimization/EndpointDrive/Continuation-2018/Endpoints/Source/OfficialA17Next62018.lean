import OfficialA17Next52018
import ThirdWingThinA17Part06
import A17NextLive62018

namespace RectangularH3.Backwards107

def wingA17Next6Hit2018 : Scope := fun a b c => a=17 ∧ 61≤b ∧ b≤63 ∧ c=b+18

theorem valid_wing_a17_next6_2018 : Valid wingA17Next6Hit2018 := by
  intro a b c _hs h
  obtain ⟨rfl,hl,hu,rfl⟩ := h
  have hb : b = 61 ∨ b = 62 ∨ b = 63 := by omega
  rcases hb with rfl | rfl | rfl
  · exact EarlyTransport46.wing_thin_17_61_actual
  · exact EarlyTransport46.wing_thin_17_62_actual
  · exact EarlyTransport46.wing_thin_17_63_actual

abbrev scopeAfterA17Next62018 := afterHit scopeAfterA17Next52018 wingA17Next6Hit2018

theorem official_after_a17_next6_2018 : H3Exact ↔ Ends scopeAfterA17Next62018 :=
  official_after_a17_next5_2018.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_wing_a17_next6_2018)).trans all_iff_ends)

theorem wing_17_61_live_after_static_2018 :
    scopeAfterHigherStaticBudget2018 17 61 79 ∧
      Cap scopeAfterHigherStaticBudget2018 17 61 79 := by
  obtain ⟨hp,hc⟩ := wing_17_61_live2018
  have hn : ¬higherStaticBudgetHit2018 17 61 79 := by
    rintro ⟨k,n,B,_,_,_,_,_,_,_,_,_,he,_,_⟩
    exact (by decide : ¬(deficit 17 61 79 ≤ 2 * L 17 61)) he
  exact ⟨⟨hp,hc,hn⟩,fun hu hp' => hc hu hp'.1⟩

#print axioms wing_17_61_live_after_static_2018
theorem wing_17_62_live_after_static_2018 :
    scopeAfterHigherStaticBudget2018 17 62 80 ∧
      Cap scopeAfterHigherStaticBudget2018 17 62 80 := by
  obtain ⟨hp,hc⟩ := wing_17_62_live2018
  have hn : ¬higherStaticBudgetHit2018 17 62 80 := by
    rintro ⟨k,n,B,_,_,_,_,_,_,_,_,_,he,_,_⟩
    exact (by decide : ¬(deficit 17 62 80 ≤ 2 * L 17 62)) he
  exact ⟨⟨hp,hc,hn⟩,fun hu hp' => hc hu hp'.1⟩

#print axioms wing_17_62_live_after_static_2018
theorem wing_17_63_live_after_static_2018 :
    scopeAfterHigherStaticBudget2018 17 63 81 ∧
      Cap scopeAfterHigherStaticBudget2018 17 63 81 := by
  obtain ⟨hp,hc⟩ := wing_17_63_live2018
  have hn : ¬higherStaticBudgetHit2018 17 63 81 := by
    rintro ⟨k,n,B,_,_,_,_,_,_,_,_,_,he,_,_⟩
    exact (by decide : ¬(deficit 17 63 81 ≤ 2 * L 17 63)) he
  exact ⟨⟨hp,hc,hn⟩,fun hu hp' => hc hu hp'.1⟩

#print axioms wing_17_63_live_after_static_2018

#print axioms valid_wing_a17_next6_2018
#print axioms official_after_a17_next6_2018
end RectangularH3.Backwards107
