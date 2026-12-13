import Decide89
import Minor2744
namespace ResearchVerification.Friedland.SquareH2.Fixed88
open SquareWidthAnchors _root_.Friedland.Binary

theorem rank2744 : BoundedSquare 14 14 := by
  apply LiftTwo.of_kernel 14 14 Minor2744.P (by decide) (by decide)
  exact selected_kernel 14 14 14 69 Minor2744.P 55 Minor2744.tail 56 Minor2744.sel
    39 Minor2744.ops (by decide) Minor2744.check

def pick (j : Fin 88) : Fin 89 := ⟨if j.val<38 then j.val else j.val+1, by split <;> omega⟩
def pair (j : Fin 88) := Fixed89.pair (pick j)

theorem special : Fixed89.pair 38=(14,14) := by decide +kernel

theorem locate (i : Fin 89) : i=38 ∨ ∃ j, pick j=i := by
  by_cases he : i.val=38
  · exact .inl (Fin.ext he)
  right
  by_cases hl : i.val<38
  · refine ⟨⟨i.val,by omega⟩,Fin.ext ?_⟩
    exact if_pos hl
  · refine ⟨⟨i.val-1,by omega⟩,Fin.ext ?_⟩
    simp only [pick]
    split <;> omega

def Left : Prop := ∀ j, BoundedSquare (pair j).1 (pair j).2

theorem iff_left : H2AnchorEquivalence.H2Exact ↔ Left := by
  rw [Fixed89.iff_left]
  refine ⟨fun h j => h (pick j),?_⟩
  intro h i
  rcases locate i with rfl|⟨j,rfl⟩
  · rw [special];exact rank2744
  · exact h j

theorem for_width (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (h : ∀ j, Trim.Uses a m (Fixed89.pick (pick j)) → BoundedSquare a (pair j).2) :
    BoundedSquare a m := by
  apply Fixed89.for_width a m ha hm
  intro i hi
  rcases locate i with rfl|⟨j,rfl⟩
  · change (Fixed89.pair 38).1 = a ∧ _ at hi
    rw [special] at hi
    rw [special,← hi.1]
    exact rank2744
  · exact h j hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem size : ∀ j : Fin 88, 2816 ≤ (pair j).1*((pair j).2*(pair j).2) := by
  decide +kernel

noncomputable def all : Bool := decide (∀ j,Fixed89.check (pick j)=true)
theorem exact_of_all (h : all=true) : H2AnchorEquivalence.H2Exact :=
  iff_left.mpr fun j => Fixed89.result (pick j) (of_decide_eq_true h j)
end ResearchVerification.Friedland.SquareH2.Fixed88
