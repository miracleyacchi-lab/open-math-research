import Wave15EightAfterThree
import MidSpareCritical

namespace RectangularH3.SubmissionWave15
open SubmissionWave14

def SpareCovered (a b c : ℕ) : Prop :=
  let r := expected a b c
  Packet.Multi.Spare.Slice a b c r ∨ Packet.Multi.Spare.Slice b a c r

structure CurrentResidual : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortEight : ShortEightAfterThree
  shortAbove : SubmissionWave10.ShortSeedsAbove 8
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → GridSpan a b c (expected a b c)
  long : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → GridSpan a b c (expected a b c)

theorem exact_iff_current : H3Exact ↔ CurrentResidual := by
  constructor
  · intro h
    have H := exact_iff_latest.mp h
    refine ⟨H.short39,H.short70,?_,H.shortAbove,
      fun a b c hs hr hc hg h4 _ => H.near a b c hs hr hc hg h4,
      fun a b c hs hr hc _ => H.long a b c hs hr hc⟩
    intro b u hm
    apply H.shortEight
    · simpa only [shortEightOpen,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false]
        using (Or.inr (Or.inr (Or.inr hm)) :
          (b,u)=(13,2) ∨ (b,u)=(15,1) ∨ (b,u)=(16,4) ∨
            (b,u)∈[(23,3),(24,3),(28,2),(29,2),(32,1),(33,1)])
    · rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact (by decide : (13,2)∉[(23,3),(24,3),(28,2),(29,2),(32,1),(33,1)]) hm
    · rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact (by decide : (16,4)∉[(23,3),(24,3),(28,2),(29,2),(32,1),(33,1)]) hm
  · intro h
    apply exact_iff_latest.mpr
    refine ⟨h.short39,h.short70,discharge_8_15_16 h.shortEight,h.shortAbove,?_,?_⟩
    · intro a b c hs hr hc hg h4
      by_cases hS : SpareCovered a b c
      · exact Packet.Multi.Spare.grid_slice hs hS
      · exact h.near a b c hs hr hc hg h4 hS
    · intro a b c hs hr hc
      by_cases hS : SpareCovered a b c
      · exact Packet.Multi.Spare.grid_slice hs hS
      · exact h.long a b c hs hr hc hS

#print axioms exact_iff_current
end RectangularH3.SubmissionWave15
