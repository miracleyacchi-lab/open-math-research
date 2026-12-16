import MidSplitGate
import MidSplitData2
import MidSplitData3
namespace RectangularH3.Packet.Split

def MoreKeys (a b c : ℕ) : Prop :=
  Flow.InList data2 a b c ∨ Flow.InList data3 a b c

theorem grid_more {a b c : ℕ} (hs : Strict a b c) (h : MoreKeys a b c) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := ha.trans hs.ordered₁
  have hc : 0<c := by have := hs.ordered₂; omega
  rcases h with h|h
  · obtain ⟨z,hz,rfl,rfl,rfl⟩ := h
    exact grid_probe ha hb hc (List.all_eq_true.mp verified2 z hz)
  obtain ⟨z,hz,rfl,rfl,rfl⟩ := h
  exact grid_probe ha hb hc (List.all_eq_true.mp verified3 z hz)

#print axioms grid_more
end RectangularH3.Packet.Split
