import A17LastLive2232
import ThirdWingThinA17Part07
namespace RectangularH3.Backwards107

def wingA17LastHit2232 : Scope := fun a b c => a=17 ∧ b=64 ∧ c=82

theorem valid_wing_a17_last_2232 : Valid wingA17LastHit2232 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  exact EarlyTransport46.wing_thin_17_64_actual

abbrev scopeAfterA17Last2232 := afterHit scopeAfterA17Next62018 wingA17LastHit2232

theorem official_after_a17_last_2232 : H3Exact ↔ Ends scopeAfterA17Last2232 :=
  official_after_a17_next6_2018.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_wing_a17_last_2232)).trans all_iff_ends)

private theorem keep_after_last_2232 {a b c : Nat}
    (h : scopeAfterA17Next62018 a b c ∧ Cap scopeAfterA17Next62018 a b c)
    (hn : a ≠ 17) : scopeAfterA17Last2232 a b c ∧ Cap scopeAfterA17Last2232 a b c :=
  ⟨⟨h.1,h.2,fun hg => hn hg.1⟩,fun hu hp => h.2 hu hp.1⟩

theorem band_live_after_a17last_2232 :
    scopeAfterA17Last2232 13 13 95 ∧ Cap scopeAfterA17Last2232 13 13 95 :=
  keep_after_last_2232 band_live_after_a17next6_2123 (by decide)

theorem d8_live_after_a17last_2232 :
    scopeAfterA17Last2232 13 38 375 ∧ Cap scopeAfterA17Last2232 13 38 375 :=
  keep_after_last_2232 d8_live_after_a17next6_2123 (by decide)

theorem g29_live_after_a17last_2232 :
    scopeAfterA17Last2232 25 47 75 ∧ Cap scopeAfterA17Last2232 25 47 75 :=
  keep_after_last_2232 g29_live_after_a17next6_2123 (by decide)

#print axioms valid_wing_a17_last_2232
#print axioms official_after_a17_last_2232
#print axioms band_live_after_a17last_2232
#print axioms d8_live_after_a17last_2232
#print axioms g29_live_after_a17last_2232
end RectangularH3.Backwards107
