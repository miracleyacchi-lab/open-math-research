import Accounting
import Axes
import CheckSmallA
import ArchivedCheckBin1800
import ArchivedCheckBin2025
import ArchivedCheckBin2048
import ArchivedCheckBin2197
namespace ResearchVerification.Friedland.SquareH2.ProvedRange
open SquareWidthAnchors _root_.Friedland.Binary Additional Collected
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem witness1728 : BoundedSquare 12 12 :=
  LiftTwo.bounded 12 12 Ex1728.P 1833 Ex1728.ops (by decide) (by decide) Ex1728.check

theorem witness1800 : BoundedSquare 8 15 :=
  LiftTwo.bounded 8 15 Ex1800.P 1899 Ex1800.ops (by decide) (by decide) Ex1800.check

theorem witness1000 : BoundedSquare 10 10 :=
  LiftTwo.bounded 10 10 Ex1000.P 1075 Ex1000.ops (by decide) (by decide) Ex1000.check

theorem witness2048 : BoundedSquare 8 16 :=
  LiftTwo.bounded 8 16 Ex2048.P 2157 Ex2048.ops (by decide) (by decide) Ex2048.check

theorem witness648 : BoundedSquare 8 9 :=
  LiftTwo.bounded 8 9 Ex648.P 701 Ex648.ops (by decide) (by decide) Ex648.check

theorem witness800 : BoundedSquare 8 10 :=
  LiftTwo.bounded 8 10 Ex800.P 866 Ex800.ops (by decide) (by decide) Ex800.check

theorem witness900 : BoundedSquare 9 10 :=
  LiftTwo.bounded 9 10 Ex900.P 969 Ex900.ops (by decide) (by decide) Ex900.check

theorem witness1296 : BoundedSquare 9 12 :=
  LiftTwo.bounded 9 12 Ex1296.P 1384 Ex1296.ops (by decide) (by decide) Ex1296.check

theorem witness1331 : BoundedSquare 11 11 :=
  LiftTwo.bounded 11 11 Ex1331.P 1418 Ex1331.ops (by decide) (by decide) Ex1331.check

theorem witness729 : BoundedSquare 9 9 :=
  LiftTwo.bounded 9 9 Ex729.P 790 Ex729.ops (by decide) (by decide) Ex729.check

theorem witness1089 : BoundedSquare 9 11 :=
  LiftTwo.bounded 9 11 Ex1089.P 1166 Ex1089.ops (by decide) (by decide) Ex1089.check

theorem witness2025 : BoundedSquare 9 15 :=
  LiftTwo.bounded 9 15 Ex2025.P 2141 Ex2025.ops (by decide) (by decide) Ex2025.check

theorem witness1584 : BoundedSquare 11 12 :=
  LiftTwo.bounded 11 12 Ex1584.P 1679 Ex1584.ops (by decide) (by decide) Ex1584.check

theorem big2197 : BoundedSquare 13 13 :=
  LiftTwo.bounded 13 13 Ex2197.P 2320 Ex2197.ops (by decide) (by decide) Ex2197.check


theorem broad (a m : ℕ) (hm : a ≤ m)
    (hl : 24 ≤ a ∨ (21 ≤ a ∧ 2*a ≤ m)) : BoundedSquare a m := by
  rcases hl with h|⟨h,h'⟩
  · exact ClosedAxes.from24 a m h hm
  · exact ClosedAxes.far a m h h'

theorem valid33 : ∀ j, 8 ≤ (knownAt j).1 ∧ (knownAt j).1 ≤ (knownAt j).2 := by
  decide +kernel

def Tail (k : ℕ) : Prop := ∀ j : Fin 33, k ≤ j.val →
  BoundedSquare (knownAt j).1 (knownAt j).2

theorem first14 (h : Tail 14) : Known := by
  intro j
  by_cases ht : 14≤j.val
  · exact h j ht
  let emb (i : Fin 14) : Fin 33 := ⟨i.val,by omega⟩
  suffices ∀ i, BoundedSquare (knownAt (emb i)).1 (knownAt (emb i)).2 from
    this ⟨j.val,by omega⟩
  intro i
  fin_cases i
  · exact witness1728
  · exact witness1800
  · exact witness1000
  · exact witness2048
  · exact witness648
  · exact witness800
  · exact witness900
  · exact witness1296
  · exact witness1331
  · exact witness729
  · exact witness1089
  · exact witness2025
  · exact witness1584
  · exact big2197

theorem known_of_parent
    (h : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2) :
    Known := by
  intro j
  obtain ⟨ha,hm⟩ := valid33 j
  obtain ⟨hc,hx⟩ := admissible ha hm
  exact h _ _ (by omega) hm hc hx (by omega) (by omega) (by omega)

theorem finite85 :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ↔
      Tail 14 ∧ smallTarget ∧ highTarget := by
  constructor
  · intro h
    have hk := known_of_parent h
    exact ⟨fun j _ => hk j,(square_split (width ClosedAxes.by_width hk)).mp h⟩
  · rintro ⟨h,h'⟩
    exact (square_split (width ClosedAxes.by_width (first14 h))).mpr h'
#print axioms broad
#print axioms first14
#print axioms finite85
end ResearchVerification.Friedland.SquareH2.ProvedRange
