import OfficialA17Next52018
import HigherStaticFixedScope2018

namespace RectangularH3.Backwards107

private theorem keep_after_a17next5_2018 {a b c : Nat}
    (h : scopeAfterHigherStaticBudget2018 a b c ∧ Cap scopeAfterHigherStaticBudget2018 a b c)
    (hn : a ≠ 17) :
    scopeAfterA17Next52018 a b c ∧ Cap scopeAfterA17Next52018 a b c :=
  ⟨⟨h.1,h.2,fun hg => hn hg.1⟩,fun hu hp => h.2 hu hp.1⟩

theorem band_live_after_a17next5_2018 :
    scopeAfterA17Next52018 13 13 95 ∧ Cap scopeAfterA17Next52018 13 13 95 :=
  keep_after_a17next5_2018 band_live_after_static_2018 (by decide)

theorem d8_live_after_a17next5_2018 :
    scopeAfterA17Next52018 13 38 375 ∧ Cap scopeAfterA17Next52018 13 38 375 :=
  keep_after_a17next5_2018 d8_live_after_static_2018 (by decide)

theorem g29_live_after_a17next5_2018 :
    scopeAfterA17Next52018 25 47 75 ∧ Cap scopeAfterA17Next52018 25 47 75 :=
  keep_after_a17next5_2018 g29_live_after_static_2018 (by decide)

#print axioms band_live_after_a17next5_2018
#print axioms d8_live_after_a17next5_2018
#print axioms g29_live_after_a17next5_2018
end RectangularH3.Backwards107
