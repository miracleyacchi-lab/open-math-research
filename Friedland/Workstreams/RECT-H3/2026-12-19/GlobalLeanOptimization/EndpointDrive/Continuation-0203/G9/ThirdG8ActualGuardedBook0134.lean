import ThirdG8DPOriginalFibre0113
import ThirdG8ActualCaps0134
import Mathlib.Data.Finset.Sort

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
noncomputable section
variable {K I J P C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] {s : ℕ}

def g8FibreOrder0134 (part : ℕ → C) (b : C) :
    letI := Classical.propDecidable
    Fin (Fintype.card {i : Fin s // part i.val = b}) ≃o {i : Fin s // part i.val = b} := by
  classical
  exact Fintype.orderIsoFinOfCardEq _ rfl

def g8ActualFibreSelections0134 (part : ℕ → C) (sel : ℕ → Prop) (b : C) : List Bool := by
  classical
  exact List.ofFn fun i => decide (sel ((g8FibreOrder0134 (s:=s) part b) i).val.val)

/-- Every guarded actual chart satisfying original G7 constraints
has an indexed DP book on each literal donor fibre. Its budget uses
the exact same form pivot and raw weights as its occupied chart. -/
theorem g8_guarded_actual_book0134
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (hr : M.rank = Fintype.card P) (hP : (M.submatrix row col).det ≠ 0)
    (part : ℕ → C) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (hD : G7OriginalDiagonal M X Y) (hS : G7OriginalBlockStar M part sel X Y)
    (cost : Fin s → ℕ) (h : G8GuardedLedger2342 M row col part sel X Y cost) (b : C) :
    letI := Classical.propDecidable
    ∃ c, G8LabelRankRoute0027 (g8ActualFibreSelections0134 (s:=s) part sel b) (Fintype.card P) c ∧
      c ≤ ∑ i : {i : Fin s // part i.val=b}, cost i.val := by
  classical
  let e := g8FibreOrder0134 (s:=s) part b
  have he : StrictMono fun j => (e j).val := e.strictMono
  let u := fun i => donorFirstCoords M col (X i)
  let v := fun i => donorSecondCoords M row col (Y i)
  have hLower := g8_same_fibre_dp_lower0113 part sel b e.toEquiv he u v cost
    (fun i => (actual_g8_dp_caps0134 M row col hr hP part sel X Y hD hS _).1)
    (fun i => (actual_g8_dp_caps0134 M row col hr hP part sel X Y hD hS _).2)
    (fun i => g8_guarded_ledger_charge2342 M row col part sel X Y cost h _)
  have hsum : (∑ i, cost (e i).val) = ∑ i : {i : Fin s // part i.val=b}, cost i.val :=
    Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
  refine ⟨_,g8_dp_attains_label_path0027 _ _,?_⟩
  rw [← hsum]
  exact hLower

#print axioms g8_guarded_actual_book0134
end
end RectangularH3.ThirdG9
