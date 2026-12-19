import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

namespace RectangularH3.External.G29
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def owner (i : Fin 608) : Fin 75 :=
  ⟨if i.val < 8 then i.val else if i.val < 14 then 8 else 9 + (i.val - 14)/9, by
    have := i.isLt
    split <;> (first | omega | (split <;> omega))⟩

def mate (k : Fin 75) : Fin 75 :=
  ⟨if k.val=74 then 74 else if k.val%2=0 then k.val+1 else k.val-1, by
    have := k.isLt
    split <;> (first | omega | (split <;> omega))⟩

def classify (k : Fin 75) : Fin 38 :=
  ⟨k.val/2, by have := k.isLt; omega⟩

theorem classify_eq_zero_iff (k : Fin 75) :
    classify k = 0 ↔ k.val = 0 ∨ k.val = 1 := by
  rw [Fin.ext_iff]
  change k.val / 2 = 0 ↔ _
  omega

theorem mate_involutive : Function.Involutive mate := by
  change ∀ k : Fin 75, mate (mate k) = k
  decide +kernel

theorem classify_mate (k : Fin 75) : classify (mate k) = classify k := by
  have h : ∀ k : Fin 75, classify (mate k) = classify k := by decide +kernel
  exact h k

theorem owner_first_two : owner 0 = 0 ∧ owner 1 = 1 := by
  decide +kernel

def starRoster01 : List (Nat × Nat × List Nat) :=
  [(20,1,[0,1]), (20,8,[0])] ++
  (List.range 5).map (fun j => (8,j+1,[0])) ++
  (List.range 11).map (fun j => (9+j,8,[0])) ++
  (List.range 17).map (fun j => (21+j,8,[0])) ++
  (List.range 31).map (fun j => (38+j,8,[1])) ++
  [(9,1,[0])]

def endExclusive (g : Nat) : Nat :=
  if g<8 then g+1 else if g=8 then 14 else 14+9*(g-8)

def reducedPointRecipe01 : List (Nat × Nat × List Nat) :=
  (List.range 608).map (fun i => (i,i,[0])) ++
  (List.range 608).map (fun i => (i,i,[1])) ++
  starRoster01.flatMap fun (g,w,ks) =>
    let i := endExclusive g - (w+1)
    (List.range w).flatMap fun k => [(i,i+1+k,ks),(i+1+k,i,ks)]

def selectedRuns01 : List (Nat×Nat) :=
  [(1,607),(1216,1316),(1318,1318),(1317,1317),(1319,1711),
   (2208,2208),(1104,1215),(608,608),(610,707),(709,709),
   (708,708),(710,1102),(1712,2207),(1103,1103),(2209,2209)]

def selectedCols01 : List Nat :=
  selectedRuns01.flatMap fun (lo,hi) =>
    (List.range (hi+1-lo)).map (lo+·)

theorem reducedPointRecipe01_size : reducedPointRecipe01.length = 2210 := by
  decide +kernel

theorem selectedCols01_size : selectedCols01.length = 2208 := by
  decide +kernel

theorem selectedCols01_valid :
    selectedCols01.all (fun i => decide (i < 2210 ∧ i ≠ 0 ∧ i ≠ 609)) = true := by
  decide +kernel

/-- No fallback value: the certificate position is bounded before access. -/
def selectedCol01 (j : Fin 2208) : Fin 2210 := by
  have hj : j.val < selectedCols01.length := by simpa only [selectedCols01_size] using j.isLt
  refine ⟨selectedCols01[j.val], ?_⟩
  have hall := (List.all_eq_true.mp selectedCols01_valid) (selectedCols01[j.val])
    (List.getElem_mem hj)
  exact (of_decide_eq_true hall).1

/-- No fallback value: both selection and decoded recipe use bounded indexing. -/
def selectedPoint01 (j : Fin 2208) : Nat × Nat × List Nat :=
  reducedPointRecipe01[(selectedCol01 j).val]'(by
    simpa only [reducedPointRecipe01_size] using (selectedCol01 j).isLt)

#print axioms selectedCol01
#print axioms selectedPoint01
end RectangularH3.External.G29
