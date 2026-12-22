import P38ScopeInterfaceRelink1237
import GF5ShardF42772Grid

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

#print axioms valid_fixed_d2_42772_0203
end RectangularH3.Backwards107
