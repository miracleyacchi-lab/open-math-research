import Joint66
import SparseGrid7
import SparseGrid9
import SparseGrid11

/-! Remove precisely the three grid witnesses from the 45 small axes.
No change is made to the remaining 21 axes or to the rectangular partition. -/
namespace FriedlandIntegration
open ResearchVerification.Friedland.RectH2.FourierPoles
open ResearchVerification.Friedland.SquareH2
open ResearchVerification.Friedland.SquareH2.Additional
open ResearchVerification.Friedland.SquareWidthAnchors
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def retained (j : Fin 42) : Fin 45 :=
  ⟨if j.val < 18 then j.val else if j.val < 28 then j.val+1
    else if j.val < 34 then j.val+2 else j.val+3,by split_ifs <;> omega⟩

theorem all_positions : ∀ i : Fin 45,
    i=18 ∨ i=29 ∨ i=36 ∨ ∃ j,retained j=i := by decide +kernel

theorem exact_positions : ∀ i j,retained i=retained j → i=j := by decide +kernel

def small42 : Prop :=
  ∀ j : Fin 42, BoundedSquare (nextPair (smallIndex (retained j))).1
    (nextPair (smallIndex (retained j))).2

theorem grid_reduction : smallTarget ↔ small42 := by
  refine ⟨fun h j => h (retained j),?_⟩
  intro h i
  rcases all_positions i with rfl | rfl | rfl | ⟨j,rfl⟩
  · rw [show nextPair (smallIndex 18)=(9,217) by decide +kernel]
    exact SparseCell7.square
  · rw [show nextPair (smallIndex 29)=(13,781) by decide +kernel]
    exact SparseCell11.square
  · rw [show nextPair (smallIndex 36)=(11,441) by decide +kernel]
    exact SparseCell9.square
  · exact h j

theorem snapshot63 :
    (OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ∧
     OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2) ↔
    (small42 ∧ highTarget) ∧
     OutsideSplit ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 :=
  snapshot66.trans (and_congr (and_congr grid_reduction Iff.rfl) Iff.rfl)
#print axioms grid_reduction
#print axioms snapshot63
end FriedlandIntegration
