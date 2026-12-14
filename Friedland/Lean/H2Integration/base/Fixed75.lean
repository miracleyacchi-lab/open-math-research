import Counts87
import Cut3150
import Cut4046
import Cut3375
import Cut3584
import Cut3468
import Cut2890
import Cut2916
import Cut3179
import Cut2925
import Cut3757
import Cut3969
import Cut3328

namespace ResearchVerification.Friedland.SquareH2.Fixed75
open SquareWidthAnchors _root_.Friedland.Binary
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rank3150 : BoundedSquare 14 15 := by
  apply LiftTwo.of_kernel 14 15 Cut3150.P (by decide) (by decide)
  exact selected_kernel 14 15 15 75 Cut3150.P 61 Cut3150.tail 61 Cut3150.sel 42 Cut3150.ops (by decide) Cut3150.check

theorem eq19 : Fixed87.pair 19=(14,15) := by decide +kernel

theorem rank4046 : BoundedSquare 14 17 := by
  apply LiftTwo.of_kernel 14 17 Cut4046.P (by decide) (by decide)
  exact selected_kernel 14 17 17 88 Cut4046.P 74 Cut4046.tail 81 Cut4046.sel 42 Cut4046.ops (by decide) Cut4046.check

theorem eq21 : Fixed87.pair 21=(14,17) := by decide +kernel

theorem rank3375 : BoundedSquare 15 15 := by
  apply LiftTwo.of_kernel 15 15 Cut3375.P (by decide) (by decide)
  exact selected_kernel 15 15 15 79 Cut3375.P 64 Cut3375.tail 70 Cut3375.sel 39 Cut3375.ops (by decide) Cut3375.check

theorem eq22 : Fixed87.pair 22=(15,15) := by decide +kernel

theorem rank3584 : BoundedSquare 14 16 := by
  apply LiftTwo.of_kernel 14 16 Cut3584.P (by decide) (by decide)
  exact selected_kernel 14 16 16 82 Cut3584.P 68 Cut3584.tail 106 Cut3584.sel 28 Cut3584.ops (by decide) Cut3584.check

theorem eq40 : Fixed87.pair 40=(14,16) := by decide +kernel

theorem rank3468 : BoundedSquare 12 17 := by
  apply LiftTwo.of_kernel 12 17 Cut3468.P (by decide) (by decide)
  exact selected_kernel 12 17 17 79 Cut3468.P 67 Cut3468.tail 70 Cut3468.sel 42 Cut3468.ops (by decide) Cut3468.check

theorem eq43 : Fixed87.pair 43=(12,17) := by decide +kernel

theorem rank2890 : BoundedSquare 10 17 := by
  apply LiftTwo.of_kernel 10 17 Cut2890.P (by decide) (by decide)
  exact selected_kernel 10 17 17 69 Cut2890.P 59 Cut2890.tail 65 Cut2890.sel 38 Cut2890.ops (by decide) Cut2890.check

theorem eq47 : Fixed87.pair 47=(10,17) := by decide +kernel

theorem rank2916 : BoundedSquare 9 18 := by
  apply LiftTwo.of_kernel 9 18 Cut2916.P (by decide) (by decide)
  exact selected_kernel 9 18 18 68 Cut2916.P 59 Cut2916.tail 55 Cut2916.sel 46 Cut2916.ops (by decide) Cut2916.check

theorem eq49 : Fixed87.pair 49=(9,18) := by decide +kernel

theorem rank3179 : BoundedSquare 11 17 := by
  apply LiftTwo.of_kernel 11 17 Cut3179.P (by decide) (by decide)
  exact selected_kernel 11 17 17 74 Cut3179.P 63 Cut3179.tail 66 Cut3179.sel 41 Cut3179.ops (by decide) Cut3179.check

theorem eq52 : Fixed87.pair 52=(11,17) := by decide +kernel

theorem rank2925 : BoundedSquare 13 15 := by
  apply LiftTwo.of_kernel 13 15 Cut2925.P (by decide) (by decide)
  exact selected_kernel 13 15 15 72 Cut2925.P 54 Cut2925.tail 47 Cut2925.sel 47 Cut2925.ops (by decide) Cut2925.check

theorem eq57 : Fixed87.pair 57=(13,15) := by decide +kernel

theorem rank3757 : BoundedSquare 13 17 := by
  apply LiftTwo.of_kernel 13 17 Cut3757.P (by decide) (by decide)
  exact selected_kernel 13 17 17 84 Cut3757.P 71 Cut3757.tail 61 Cut3757.sel 52 Cut3757.ops (by decide) Cut3757.check

theorem eq58 : Fixed87.pair 58=(13,17) := by decide +kernel

theorem rank3969 : BoundedSquare 9 21 := by
  apply LiftTwo.of_kernel 9 21 Cut3969.P (by decide) (by decide)
  exact selected_kernel 9 21 21 81 Cut3969.P 73 Cut3969.tail 73 Cut3969.sel 49 Cut3969.ops (by decide) Cut3969.check

theorem eq68 : Fixed87.pair 68=(9,21) := by decide +kernel

theorem rank3328 : BoundedSquare 13 16 := by
  apply LiftTwo.of_kernel 13 16 Cut3328.P (by decide) (by decide)
  exact selected_kernel 13 16 16 78 Cut3328.P 65 Cut3328.tail 71 Cut3328.sel 39 Cut3328.ops (by decide) Cut3328.check

theorem eq77 : Fixed87.pair 77=(13,16) := by decide +kernel

def mapData : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,44,45,46,48,50,51,53,54,55,56,59,60,61,62,63,64,65,66,67,69,70,71,72,73,74,75,76,78,79,80,81,82,83,84,85,86]
def pick (j : Fin 75) : Fin 87 := ⟨(mapData[j.val]?.getD 0)%87,Nat.mod_lt _ (by decide)⟩
def pair (j : Fin 75) := Fixed87.pair (pick j)

theorem locate : ∀ i : Fin 87, i=19 ∨ i=21 ∨ i=22 ∨ i=40 ∨ i=43 ∨ i=47 ∨ i=49 ∨ i=52 ∨ i=57 ∨ i=58 ∨ i=68 ∨ i=77 ∨ ∃ j, pick j=i := by decide +kernel

def Left : Prop := ∀ j, BoundedSquare (pair j).1 (pair j).2

theorem exact_iff : SquareOfficial.H2 ↔ Left := by
  rw [SquareOfficial.exact_iff]
  refine ⟨fun h j => h (pick j),?_⟩
  intro h i
  rcases locate i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,rfl⟩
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
  · rw [eq68];exact rank3969
  · rw [eq77];exact rank3328
  · exact h j

theorem for_width (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (h : ∀ j, SquareOfficial.Used a m (pick j) → BoundedSquare a (pair j).2) :
    BoundedSquare a m := by
  apply Fixed87.for_width a m ha hm
  intro i hi
  rcases locate i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,rfl⟩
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
  · have e : (Fixed87.pair 68).1=a := hi.1
    rw [eq68] at e
    rw [eq68,← e]
    exact rank3969
  · have e : (Fixed87.pair 77).1=a := hi.1
    rw [eq77] at e
    rw [eq77,← e]
    exact rank3328
  · exact h j hi

theorem size : ∀ j : Fin 75, 4212 ≤ (pair j).1*((pair j).2*(pair j).2) := by decide +kernel

def lower : ℕ → ℕ
  | 8 => 33
  | 9 => 28
  | 10 => 23
  | 11 => 20
  | 12 => 25
  | 13 => 18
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

theorem totals : (∑ j,RowBands.localCount (pick j))=250 ∧
    (∑ j,RowBands.rowCount (pick j))=124655 := by decide +kernel

noncomputable def all : Bool :=
  decide (∀ j, Fixed89.check (Fixed88.pick (Fixed87.pick (pick j)))=true)
theorem exact_of_all (h : all=true) : SquareOfficial.H2 :=
  exact_iff.mpr fun j => Fixed89.result (Fixed88.pick (Fixed87.pick (pick j))) (of_decide_eq_true h j)
end ResearchVerification.Friedland.SquareH2.Fixed75
