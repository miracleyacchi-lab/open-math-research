import ThirdG8ActualGuardedCost0245
import ThirdG8ActualFlatMargin0134
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {K I J P C : Type*} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] [Fintype C] {s : ℕ}

/-- High-rank normalized physical chart of an ordinary singleton
receiver: the genuine selected edges are completely paid by the literal
guarded prefix ranks. With the one bridge removed the graph carries
A B−4 labels; its four units are put back only on the joined chart. -/
theorem g9_actual_singleton_flat_occupied0245
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (hr : M.rank = Fintype.card P) (hP : (M.submatrix row col).det ≠ 0)
    (part : ℕ → C) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (hD : G7OriginalDiagonal M X Y) (hS : G7OriginalBlockStar M part sel X Y)
    (cost : Fin s → ℕ) (h : G8GuardedLedger2342 M row col part sel X Y cost)
    (hR : 3≤Fintype.card P) (hA : Fintype.card P≤Fintype.card I)
    (hB : Fintype.card P≤Fintype.card J)
    (hFlat : ∀ b, 2*(g8ActualFibreSelections0134 (s:=s) part sel b).length≤Fintype.card P+1)
    (hEdges : Fintype.card I*Fintype.card J ≤
       (∑ b, g8OriginalEdgeCount0134 (g8ActualFibreSelections0134 (s:=s) part sel b))+4)
    (special actualCodim : ℚ)
    (hSpecial : 4≤special) (hJoin : (∑ i,(cost i:ℚ))+special≤actualCodim) :
    ((Fintype.card P*(Fintype.card I+Fintype.card J-Fintype.card P)-1:ℕ):ℚ)<actualCodim := by
  classical
  let r := Fintype.card P
  let A := Fintype.card I
  let B := Fintype.card J
  let S := g8ActualFibreSelections0134 (s:=s) part sel
  have hPaid₁ : (∑ b, g8OriginalEdgeCount0134 (S b)) ≤ ∑ b, g8RankDP0027 (S b) r :=
    Finset.sum_le_sum (s:=Finset.univ) (fun b _ => g8_actual_flat_margin0134 (S b) r (hFlat b))
  have hPaid₂ := g8_actual_guarded_cost_total0245 M row col hr hP part sel X Y hD hS cost h
  change (∑ b, g8RankDP0027 (S b) r) ≤ ∑ i, cost i at hPaid₂
  have hPaid : A*B≤(∑ i, cost i)+4 := hEdges.trans (Nat.add_le_add_right (hPaid₁.trans hPaid₂) 4)
  have hPaidQ : (A:ℚ)*B ≤ (∑ i,(cost i:ℚ))+4 := by exact_mod_cast hPaid
  have hsub : A+B-r=A+(B-r) := by omega
  have hDim : r*(A+B-r)≤A*B := calc
    r*(A+B-r)=r*A+r*(B-r) := by rw [hsub,Nat.mul_add]
    _ ≤ r*A+A*(B-r) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hA) _
    _ = A*B := by rw [Nat.mul_comm r A,←Nat.mul_add,Nat.add_sub_of_le hB]
  have hx : 0<r*(A+B-r) := Nat.mul_pos (by omega) (by omega)
  have hy : r*(A+B-r)-1<A*B := by omega
  have hy' : ((r*(A+B-r)-1:ℕ):ℚ)<(A:ℚ)*B := by exact_mod_cast hy
  change ((r*(A+B-r)-1:ℕ):ℚ)<actualCodim
  linarith only [hy',hPaidQ,hSpecial,hJoin]

#print axioms g9_actual_singleton_flat_occupied0245
end RectangularH3.ThirdG9
