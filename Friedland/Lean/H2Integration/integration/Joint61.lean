import Joint63
import PureCoordinates

namespace FriedlandIntegration
open ResearchVerification.Friedland.RectH2.FourierPoles
open ResearchVerification.Friedland.SquareH2
open ResearchVerification.Friedland.SquareH2.Additional
open ResearchVerification.Friedland.SquareWidthAnchors
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def afterPure (j : Fin 40) : Fin 42 :=
  ⟨if j.val < 31 then j.val else if j.val < 37 then j.val+1 else j.val+2,
    by split_ifs <;> omega⟩

theorem pure_positions : ∀ i : Fin 42, i=31 ∨ i=38 ∨ ∃ j,afterPure j=i := by decide +kernel
theorem pure_inj : ∀ i j,afterPure i=afterPure j → i=j := by decide +kernel

def small40 : Prop :=
  ∀ j : Fin 40, BoundedSquare (nextPair (smallIndex (retained (afterPure j)))).1
    (nextPair (smallIndex (retained (afterPure j)))).2

theorem pure_reduction : small42 ↔ small40 := by
  refine ⟨fun h j => h (afterPure j),?_⟩
  intro h i
  rcases pure_positions i with rfl | rfl | ⟨j,rfl⟩
  · rw [show nextPair (smallIndex (retained 31))=(11,36) by decide +kernel]
    exact PureSlices.pure11
  · rw [show nextPair (smallIndex (retained 38))=(13,55) by decide +kernel]
    exact PureSlices.pure13
  · exact h j

theorem snapshot61 :
    (OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ∧
     OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2) ↔
    (small40 ∧ highTarget) ∧
     OutsideSplit ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 :=
  snapshot63.trans (and_congr (and_congr pure_reduction Iff.rfl) Iff.rfl)
#print axioms pure_reduction
#print axioms snapshot61
end FriedlandIntegration
