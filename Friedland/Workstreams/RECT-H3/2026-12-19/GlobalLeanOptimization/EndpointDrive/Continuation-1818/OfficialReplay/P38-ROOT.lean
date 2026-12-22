import OfficialD2AfterG290203
import GF5ShardF42772Grid

/-! Source only until the distinct original 42772 configuration yields
its own exact_grid. No transfer of the 42566 finite-field certificate. -/
namespace RectangularH3.Backwards107

def fixedD242772Hit0203 (a b c : ℕ) : Prop := (a,b,c) = (4,27,72)

theorem valid_fixed_d2_42772_0203 : Valid fixedD242772Hit0203 := by
  intro a b c _ h
  unfold fixedD242772Hit0203 at h
  obtain ⟨ha,hbc⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
  subst a
  subst b
  subst c
  exact Packed5.GF5ShardF42772.exact_grid

abbrev scopeAfterG29D2Both0203 := afterHit scopeAfterG29D2425660203 fixedD242772Hit0203

theorem official_after_g29_and_d2_both_0203 : H3Exact ↔ Ends scopeAfterG29D2Both0203 :=
  official_after_g29_and_d2_42566_0203.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_fixed_d2_42772_0203)).trans all_iff_ends)

theorem no_second_deficit_after_g29_and_d2_both_0203 {a b c : ℕ}
    (hs : Strict a b c) (hp : scopeAfterG29D2Both0203 a b c)
    (he : deficit a b c = L a b+2) : False :=
  hp.2.2 (p37_second_remaining_0203.mp ⟨hs,hp.1,hp.2.1,he⟩)

#print axioms valid_fixed_d2_42772_0203
#print axioms official_after_g29_and_d2_both_0203
#print axioms no_second_deficit_after_g29_and_d2_both_0203
end RectangularH3.Backwards107
