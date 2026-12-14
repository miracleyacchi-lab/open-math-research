import Covered75
import Cut4212

namespace ResearchVerification.Friedland.SquareH2.Fixed74
open SquareWidthAnchors _root_.Friedland.Binary
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rank3150 : BoundedSquare 14 15 := Fixed75.rank3150
theorem eq19 : Fixed87.pair 19=(14,15) := Fixed75.eq19

theorem rank4046 : BoundedSquare 14 17 := Fixed75.rank4046
theorem eq21 : Fixed87.pair 21=(14,17) := Fixed75.eq21

theorem rank3375 : BoundedSquare 15 15 := Fixed75.rank3375
theorem eq22 : Fixed87.pair 22=(15,15) := Fixed75.eq22

theorem rank3584 : BoundedSquare 14 16 := Fixed75.rank3584
theorem eq40 : Fixed87.pair 40=(14,16) := Fixed75.eq40

theorem rank3468 : BoundedSquare 12 17 := Fixed75.rank3468
theorem eq43 : Fixed87.pair 43=(12,17) := Fixed75.eq43

theorem rank2890 : BoundedSquare 10 17 := Fixed75.rank2890
theorem eq47 : Fixed87.pair 47=(10,17) := Fixed75.eq47

theorem rank2916 : BoundedSquare 9 18 := Fixed75.rank2916
theorem eq49 : Fixed87.pair 49=(9,18) := Fixed75.eq49

theorem rank3179 : BoundedSquare 11 17 := Fixed75.rank3179
theorem eq52 : Fixed87.pair 52=(11,17) := Fixed75.eq52

theorem rank2925 : BoundedSquare 13 15 := Fixed75.rank2925
theorem eq57 : Fixed87.pair 57=(13,15) := Fixed75.eq57

theorem rank3757 : BoundedSquare 13 17 := Fixed75.rank3757
theorem eq58 : Fixed87.pair 58=(13,17) := Fixed75.eq58

theorem rank4212 : BoundedSquare 13 18 := by
  apply LiftTwo.of_kernel 13 18 Cut4212.P (by decide) (by decide)
  exact Wide.selected_kernel 13 18 18 90 Cut4212.P 77 Cut4212.tail 106 Cut4212.sel 34 Cut4212.ops (by decide) Cut4212.check

theorem eq59 : Fixed87.pair 59=(13,18) := by decide +kernel

theorem rank3969 : BoundedSquare 9 21 := Fixed75.rank3969
theorem eq68 : Fixed87.pair 68=(9,21) := Fixed75.eq68

theorem rank3328 : BoundedSquare 13 16 := Fixed75.rank3328
theorem eq77 : Fixed87.pair 77=(13,16) := Fixed75.eq77

def mapData : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,44,45,46,48,50,51,53,54,55,56,60,61,62,63,64,65,66,67,69,70,71,72,73,74,75,76,78,79,80,81,82,83,84,85,86]
def pick (j : Fin 74) : Fin 87 := ⟨(mapData[j.val]?.getD 0)%87,Nat.mod_lt _ (by decide)⟩
def pair (j : Fin 74) := Fixed87.pair (pick j)

theorem locate : ∀ i : Fin 87, i=19 ∨ i=21 ∨ i=22 ∨ i=40 ∨ i=43 ∨ i=47 ∨ i=49 ∨ i=52 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=68 ∨ i=77 ∨ ∃ j, pick j=i := by decide +kernel

def Left : Prop := ∀ j, BoundedSquare (pair j).1 (pair j).2

theorem exact_iff : SquareOfficial.H2 ↔ Left := by
  rw [SquareOfficial.exact_iff]
  refine ⟨fun h j => h (pick j),?_⟩
  intro h i
  rcases locate i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,rfl⟩
  · rw [eq19];exact rank3150
  · rw [eq21];exact rank4046
  · rw [eq22];exact rank3375
  · rw [eq40];exact rank3584
  · rw [eq43];exact rank3468
  · rw [eq47];exact rank2890
  · rw [eq49];exact rank2916
  · rw [eq52];exact rank3179
  · rw [eq57];exact rank2925
  · rw [eq58];exact rank3757
  · rw [eq59];exact rank4212
  · rw [eq68];exact rank3969
  · rw [eq77];exact rank3328
  · exact h j

theorem for_width (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (h : ∀ j, SquareOfficial.Used a m (pick j) → BoundedSquare a (pair j).2) :
    BoundedSquare a m := by
  apply Fixed87.for_width a m ha hm
  intro i hi
  rcases locate i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,rfl⟩
  · have e : (Fixed87.pair 19).1=a := hi.1
    rw [eq19] at e
    rw [eq19,← e]
    exact rank3150
  · have e : (Fixed87.pair 21).1=a := hi.1
    rw [eq21] at e
    rw [eq21,← e]
    exact rank4046
  · have e : (Fixed87.pair 22).1=a := hi.1
    rw [eq22] at e
    rw [eq22,← e]
    exact rank3375
  · have e : (Fixed87.pair 40).1=a := hi.1
    rw [eq40] at e
    rw [eq40,← e]
    exact rank3584
  · have e : (Fixed87.pair 43).1=a := hi.1
    rw [eq43] at e
    rw [eq43,← e]
    exact rank3468
  · have e : (Fixed87.pair 47).1=a := hi.1
    rw [eq47] at e
    rw [eq47,← e]
    exact rank2890
  · have e : (Fixed87.pair 49).1=a := hi.1
    rw [eq49] at e
    rw [eq49,← e]
    exact rank2916
  · have e : (Fixed87.pair 52).1=a := hi.1
    rw [eq52] at e
    rw [eq52,← e]
    exact rank3179
  · have e : (Fixed87.pair 57).1=a := hi.1
    rw [eq57] at e
    rw [eq57,← e]
    exact rank2925
  · have e : (Fixed87.pair 58).1=a := hi.1
    rw [eq58] at e
    rw [eq58,← e]
    exact rank3757
  · have e : (Fixed87.pair 59).1=a := hi.1
    rw [eq59] at e
    rw [eq59,← e]
    exact rank4212
  · have e : (Fixed87.pair 68).1=a := hi.1
    rw [eq68] at e
    rw [eq68,← e]
    exact rank3969
  · have e : (Fixed87.pair 77).1=a := hi.1
    rw [eq77] at e
    rw [eq77,← e]
    exact rank3328
  · exact h j hi

theorem size : ∀ j : Fin 74, 4335 ≤ (pair j).1*((pair j).2*(pair j).2) := by decide +kernel

def lower : ℕ → ℕ
  | 8 => 33
  | 9 => 28
  | 10 => 23
  | 11 => 20
  | 12 => 25
  | 13 => 19
  | 14 => 18
  | 15 => 17
  | 16 => 20
  | 17 => 18
  | 18 => 21
  | 19 => 23
  | 20 => 20
  | 21 => 23
  | 22 => 25
  | 23 => 23
  | a => a

theorem bounds : ∀ j, lower (pair j).1 ≤ (pair j).2 := by decide +kernel

theorem initial (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m) (hs : m < lower a) : BoundedSquare a m := by
  apply for_width a m ha hm
  intro j h
  have he : (pair j).1=a := h.1
  have hl : (pair j).2 ≤ m := h.2.1
  have hh := bounds j
  rw [he] at hh
  omega

theorem totals : (∑ j,RowBands.localCount (pick j))=249 ∧
    (∑ j,RowBands.rowCount (pick j))=123823 := by decide +kernel

noncomputable def all : Bool :=
  decide (∀ j, Fixed89.check (Fixed88.pick (Fixed87.pick (pick j)))=true)
theorem exact_of_all (h : all=true) : SquareOfficial.H2 :=
  exact_iff.mpr fun j => Fixed89.result (Fixed88.pick (Fixed87.pick (pick j))) (of_decide_eq_true h j)

theorem wide_range : ∀ j, (pair j).1*((pair j).2*(pair j).2) < 16777216 ∧
    expected (pair j).1 (pair j).2 * ((pair j).1+((pair j).2+(pair j).2)) < 16777216 := by
  decide +kernel

theorem exact_of_mixed (H : ∀ j, BoundedSquare (pair j).1 (pair j).2 ∨
    ∃ len,0 < len ∧ RowBands.PointChecks
      (DiagonalStack.Frozen.atIndex (RowBands.index (pick j))) len) : SquareOfficial.H2 := by
  apply exact_iff.mpr
  intro j
  rcases H j with h|⟨len,hl,h⟩
  · exact h
  · exact RowBands.one _ len hl ((RowBands.point_checks _ _).mp h)
end ResearchVerification.Friedland.SquareH2.Fixed74
