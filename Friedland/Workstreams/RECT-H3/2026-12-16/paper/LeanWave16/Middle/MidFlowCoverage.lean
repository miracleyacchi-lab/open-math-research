import MidMaskSparse
import MidFlowGate
import MidFlowDataA
import MidFlowDataB
import MidFlowDataC
import MidFlowMask

/-! No implication that every lower key appears in the positive tables.
The converse direction is not used. -/
namespace RectangularH3.MidWave16
open Packet

def Additional (a b c : ℕ) : Prop :=
  Flow.InList Flow.dataA a b c ∨ Flow.InList Flow.dataB a b c ∨
  Flow.InList Flow.dataC a b c ∨ Mask.InList Mask.data0Extra a b c

theorem grid_additional {a b c : ℕ} (hs : Strict a b c) (h : Additional a b c) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := ha.trans hs.ordered₁
  have hc : 0<c := by have := hs.ordered₂; omega
  rcases h with h|h|h|h
  · obtain ⟨_,hp⟩ := Flow.checked_list Flow.verifiedA h
    exact Flow.grid_probe ha hb hc hp
  · obtain ⟨_,hp⟩ := Flow.checked_list Flow.verifiedB h
    exact Flow.grid_probe ha hb hc hp
  · obtain ⟨_,hp⟩ := Flow.checked_list Flow.verifiedC h
    exact Flow.grid_probe ha hb hc hp
  obtain ⟨_,hp⟩ := Mask.checked_list Mask.verified0Extra h
  exact Mask.grid_probe ha hb hc hp


#print axioms grid_additional
end RectangularH3.MidWave16
