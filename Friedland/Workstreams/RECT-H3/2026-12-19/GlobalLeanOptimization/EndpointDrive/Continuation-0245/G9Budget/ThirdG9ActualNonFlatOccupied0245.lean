import ThirdG8ActualOrdinaryMass0203
import ThirdG8ActualGuardedCost0245
import ThirdG9ActualSingletonMargin0203

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {K I J P C : Type*} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] [Fintype C] {s : ℕ}

/-- The nonflat ordinary-singleton debit is evaluated from the actual
original partial stars.  It supplies the exact hOrd of the accepted
singleton arithmetic, not a uniform dimension estimate from a full
donor independently specialised for each group. -/
theorem g9_actual_singleton_nonflat_occupied0245
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (hr : M.rank = Fintype.card P) (hP : (M.submatrix row col).det ≠ 0)
    (part : ℕ → C) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (hD : G7OriginalDiagonal M X Y) (hS : G7OriginalBlockStar M part sel X Y)
    (cost : Fin s → ℕ) (h : G8GuardedLedger2342 M row col part sel X Y cost)
    (t N D : ℕ) (ht : 2≤t)
    (hR : 2≤Fintype.card P) (hNonflat : Fintype.card P+2≤2*t)
    (hA : 2*t≤Fintype.card I) (hB : Fintype.card I≤Fintype.card J)
    (hNs : s=N-3) (hN : 3≤N) (hD0 : 1≤D)
    (hArea : N+D=Fintype.card I*Fintype.card J)
    (hDemand : (D:ℤ)=(t-1:ℤ)*((Fintype.card I:ℤ)+Fintype.card J-t))
    (hWidth : ∀ b, (g8ActualFibreSelections0134 (s:=s) part sel b).length≤t)
    (hMass : 2*(∑ b, g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=s) part sel b))=D-1)
    (special actualCodim : ℚ)
    (hSpecial : min (4:ℚ) (Fintype.card P+1)≤special)
    (hJoin : (∑ i,(cost i:ℚ))+special≤actualCodim) :
    ((Fintype.card P*(Fintype.card I+Fintype.card J-Fintype.card P)-1:ℕ):ℚ)<actualCodim := by
  classical
  let r := Fintype.card P
  let A := Fintype.card I
  let B := Fintype.card J
  let S := g8ActualFibreSelections0134 (s:=s) part sel
  let σ : ℚ := ((g8RectangleCost2342 t r:ℚ)-t)/((t:ℚ)*((t:ℚ)-1))
  have hDP := g8_actual_guarded_cost_total0245 M row col hr hP part sel X Y hD hS cost h
  have hDPQ : (∑ b,(g8RankDP0027 (S b) r:ℚ)) ≤ ∑ i,(cost i:ℚ) := by exact_mod_cast hDP
  have hPay := (g8_actual_all_ordinary_mass0203 S t r s (D-1) (by omega : 0<r)
    hWidth (g8_actual_fibre_lengths_sum0245 part sel) hMass).trans hDPQ
  have hσ : g8StarSlope0203 t r/2=σ := by
    dsimp [g8StarSlope0203,σ,g8TailWeight2342]
    rw [div_div, div_mul_cancel₀ _ (by norm_num : (2:ℚ)≠0)]
  rw [hσ,hNs] at hPay
  have hCast : (2:ℚ)≤t := by exact_mod_cast ht
  have hσ1 : σ≤1 := by
    unfold σ
    apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
    have hCap : (g8RectangleCost2342 t r:ℚ) ≤ (t:ℚ)*t := by
      exact_mod_cast g8_rectangle_le_square2342 (t:ℤ) (r:ℤ)
    linarith only [hCap]
  have hPaid : ((N-3:ℕ):ℚ)+((D-1:ℕ):ℚ)-(D:ℚ)*(1-σ)≤∑ i,(cost i:ℚ) := by
    rw [Nat.cast_sub hD0,Nat.cast_one] at hPay ⊢
    nlinarith only [hPay,hσ1]
  exact g9_singleton_nonflat_occupied_budget0203 A B r t N D hR ht hNonflat hA hB hN hD0
    hArea hDemand _ special actualCodim hPaid hSpecial hJoin

#print axioms g9_actual_singleton_nonflat_occupied0245
end RectangularH3.ThirdG9
