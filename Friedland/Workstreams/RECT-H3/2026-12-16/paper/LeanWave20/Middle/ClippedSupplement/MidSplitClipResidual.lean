import MidSplitClipRoster
import MidSplitClipCovered
import MidSplitClipProof1
import MidSplitClipProof0
import Q13TerminalFixed20

namespace RectangularH3.Packet.SplitClip

def GridOn (ks : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ a b c, (a,b,c) ∈ ks → GridSpan a b c (expected a b c)

theorem solved_grid : GridOn solved := by
  intro a b c h
  simp only [solved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩
  · exact QuotientBinary.seed_13_13_30_window
  · exact grid_16_21_46
  · exact grid_17_18_44
  · exact grid_17_37_86
  · exact grid_20_22_47
  · exact grid_20_24_50
  · exact grid_20_27_51
  · exact grid_21_63_158
  · exact grid_22_24_61
  · exact grid_24_24_51
  · exact grid_21_53_134

/-- This is a reduction only for `prior`, not all possible H3 parameters. -/
theorem residual_iff : GridOn prior ↔ GridOn residual := by
  rw [← residual_exact]
  constructor
  · intro h a b c hm
    exact h a b c (List.mem_filter.mp hm).1
  intro h a b c hm
  by_cases hs : (a,b,c) ∈ solved
  · exact solved_grid a b c hs
  exact h a b c (List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩)

#print axioms solved_grid
#print axioms residual_iff
end RectangularH3.Packet.SplitClip
