import Fixed88
import Short2816
namespace ResearchVerification.Friedland.SquareH2.Fixed87
open SquareWidthAnchors _root_.Friedland.Binary

theorem rank2816 : BoundedSquare 11 16 := by
  apply LiftTwo.of_kernel 11 16 Short2816.P (by decide) (by decide)
  exact Clip16.kernel Short2816.P Short2816.tail Short2816.sel Short2816.ops Short2816.check

def pick (j : Fin 87) : Fin 88 := ⟨if j.val<71 then j.val else j.val+1, by split <;> omega⟩
def pair (j : Fin 87) := Fixed88.pair (pick j)

theorem special : Fixed88.pair 71=(11,16) := by decide +kernel

theorem locate (i : Fin 88) : i=71 ∨ ∃ j, pick j=i := by
  by_cases he : i.val=71
  · exact .inl (Fin.ext he)
  right
  by_cases hl : i.val<71
  · refine ⟨⟨i.val,by omega⟩,Fin.ext ?_⟩
    exact if_pos hl
  · refine ⟨⟨i.val-1,by omega⟩,Fin.ext ?_⟩
    simp only [pick]
    split <;> omega

def Left : Prop := ∀ j, BoundedSquare (pair j).1 (pair j).2

theorem iff_left : H2AnchorEquivalence.H2Exact ↔ Left := by
  rw [Fixed88.iff_left]
  refine ⟨fun h j => h (pick j),?_⟩
  intro h i
  rcases locate i with rfl|⟨j,rfl⟩
  · rw [special];exact rank2816
  · exact h j

theorem for_width (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (h : ∀ j, Trim.Uses a m (Fixed89.pick (Fixed88.pick (pick j))) → BoundedSquare a (pair j).2) :
    BoundedSquare a m := by
  apply Fixed88.for_width a m ha hm
  intro i hi
  rcases locate i with rfl|⟨j,rfl⟩
  · change (Fixed88.pair 71).1 = a ∧ _ at hi
    rw [special] at hi
    rw [special,← hi.1]
    exact rank2816
  · exact h j hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem size : ∀ j : Fin 87, 2890 ≤ (pair j).1*((pair j).2*(pair j).2) := by
  decide +kernel

noncomputable def all : Bool := decide (∀ j,Fixed89.check (Fixed88.pick (pick j))=true)
theorem exact_of_all (h : all=true) : H2AnchorEquivalence.H2Exact :=
  iff_left.mpr fun j => Fixed89.result (Fixed88.pick (pick j)) (of_decide_eq_true h j)
end ResearchVerification.Friedland.SquareH2.Fixed87
