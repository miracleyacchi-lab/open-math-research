import FirstAxis557Cut0058
import FirstAxis51822P230058
import EvenShortSmall0058
import EarlyEvenSmallRank0058

namespace RectangularH3.Backwards107

def evenSmallShortHit0058 : Scope := fun a b c =>
  ∃ m : Nat, b=2*m ∧ ((a=5 ∧ 9≤m ∧ c=2*m+4) ∨ (a=6 ∧ 7≤m ∧ c=2*m+5))

theorem valid_even_small_short0058 : Valid evenSmallShortHit0058 := by
  rintro a b c _ ⟨m,rfl,h⟩
  rcases h with ⟨rfl,hm,rfl⟩ | ⟨rfl,hm,rfl⟩
  · change GridSpan 5 (2*m) (2*m+4) (expected 5 (2*m) (2*m+4))
    rw [expected_even_five_short0058 (by omega : 8≤m)]
    exact EarlyTransport46.grid_even_short_small0058 (a:=5) (by decide) (by omega)
  · change GridSpan 6 (2*m) (2*m+5) (expected 6 (2*m) (2*m+5))
    rw [expected_even_six_short0058 hm]
    exact EarlyTransport46.grid_even_short_small0058 (a:=6) (by decide) hm

abbrev scopeAfterEvenSmallShort0058 := afterHit scopeAfterFirstAxis5570058 evenSmallShortHit0058

theorem official_after_even_small_short0058 : H3Exact ↔ Ends scopeAfterEvenSmallShort0058 :=
  official_after_first_axis_557_0058.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_even_small_short0058)).trans all_iff_ends)

theorem even_small_short_nonempty0058 :
    Strict 5 18 22 ∧ scopeAfterFirstAxis5570058 5 18 22 ∧ Cap scopeAfterFirstAxis5570058 5 18 22 ∧
      ¬scopeAfterEvenSmallShort0058 5 18 22 := by
  obtain ⟨hs,hp,hc⟩ := first_axis_51822_p23_live0058
  exact ⟨hs,hp,hc,fun h => h.2.2 ⟨9,rfl,Or.inl ⟨rfl,by decide,rfl⟩⟩⟩

#print axioms valid_even_small_short0058
#print axioms official_after_even_small_short0058
#print axioms even_small_short_nonempty0058
end RectangularH3.Backwards107
