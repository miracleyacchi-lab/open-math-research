import MidSplitClipKeys
import MidSplitClipGate

/-! Concrete unconditional tangent-grid witnesses from the clipped
three-current checker. These rows do not rely on the untrusted solver. -/
namespace RectangularH3.Packet.SplitClip

theorem grid_17_18_44 : GridSpan 17 18 44 (expected 17 18 44) :=
  grid_list (by decide) verify0 key_grid_17_18_44
#print axioms grid_17_18_44

theorem grid_20_22_47 : GridSpan 20 22 47 (expected 20 22 47) :=
  grid_list (by decide) verify0 key_grid_20_22_47
#print axioms grid_20_22_47

theorem grid_20_24_50 : GridSpan 20 24 50 (expected 20 24 50) :=
  grid_list (by decide) verify1 key_grid_20_24_50
#print axioms grid_20_24_50

theorem grid_20_27_51 : GridSpan 20 27 51 (expected 20 27 51) :=
  grid_list (by decide) verify1 key_grid_20_27_51
#print axioms grid_20_27_51

theorem grid_16_21_46 : GridSpan 16 21 46 (expected 16 21 46) :=
  grid_list (by decide) verify2 key_grid_16_21_46
#print axioms grid_16_21_46

theorem grid_17_37_86 : GridSpan 17 37 86 (expected 17 37 86) :=
  grid_list (by decide) verify2 key_grid_17_37_86
#print axioms grid_17_37_86

theorem grid_21_63_158 : GridSpan 21 63 158 (expected 21 63 158) :=
  grid_list (by decide) verify3 key_grid_21_63_158
#print axioms grid_21_63_158

theorem grid_22_24_61 : GridSpan 22 24 61 (expected 22 24 61) :=
  grid_list (by decide) verify3 key_grid_22_24_61
#print axioms grid_22_24_61

def certified (a b c : ℕ) : Prop :=
  (a=17 ∧ b=18 ∧ c=44) ∨
  (a=20 ∧ b=22 ∧ c=47) ∨
  (a=20 ∧ b=24 ∧ c=50) ∨
  (a=20 ∧ b=27 ∧ c=51) ∨
  (a=16 ∧ b=21 ∧ c=46) ∨
  (a=17 ∧ b=37 ∧ c=86) ∨
  (a=21 ∧ b=63 ∧ c=158) ∨
  (a=22 ∧ b=24 ∧ c=61)

theorem certified_grid {a b c : ℕ} (hc : certified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact grid_17_18_44
  · exact grid_20_22_47
  · exact grid_20_24_50
  · exact grid_20_27_51
  · exact grid_16_21_46
  · exact grid_17_37_86
  · exact grid_21_63_158
  · exact grid_22_24_61

#print axioms certified_grid
end RectangularH3.Packet.SplitClip
