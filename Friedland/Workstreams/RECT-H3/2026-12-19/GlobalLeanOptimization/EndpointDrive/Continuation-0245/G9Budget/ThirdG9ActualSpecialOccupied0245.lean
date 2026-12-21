import ThirdG8ActualGuardedCost0245
import ThirdG8ActualSingleStarCost0245
import ThirdG9ActualSpecialMargin0245
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {K I J P C : Type*} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] [Fintype C] {s : ℕ}

/-- The ordinary cost is evaluated on every guarded occupied chart of
the actual one-star-per-donor special source. Its chronological
selected flags and edge mass refer to the original labelled fibre,
and the sum includes untouched donor fibres. -/
theorem g8_actual_special_guarded_margin0245
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (hr : M.rank = Fintype.card P) (hP : (M.submatrix row col).det ≠ 0)
    (part : ℕ → C) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (hD : G7OriginalDiagonal M X Y) (hS : G7OriginalBlockStar M part sel X Y)
    (cost : Fin s → ℕ) (h : G8GuardedLedger2342 M row col part sel X Y cost)
    (shape : C → G8SingleStarFibre0245) (W D : ℕ)
    (hR : 2≤Fintype.card P) (hW : 0<W)
    (hShapes : ∀ b, g8ActualFibreSelections0134 (s:=s) part sel b = (shape b).flags)
    (hLegal : ∀ b, (shape b).legal W)
    (hEdges : 2 * (∑ b, (shape b).degree)=D) :
    let θ : ℚ := min 1 ((2*(Fintype.card P:ℚ)-1)/(2*W))
    (s:ℚ)+θ*D ≤ ∑ i, (cost i:ℚ) := by
  classical
  dsimp only
  let θ : ℚ := min 1 ((2*(Fintype.card P:ℚ)-1)/(2*W))
  have hDP := g8_actual_guarded_cost_total0245 M row col hr hP part sel X Y hD hS cost h
  have hDPQ : (∑ b, (g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b)
      (Fintype.card P):ℚ)) ≤ ∑ i, (cost i:ℚ) := by exact_mod_cast hDP
  have hf : (∑ b, (shape b).flags.length)=s := by
    simp_rw [← hShapes]
    exact g8_actual_fibre_lengths_sum0245 part sel
  have hfQ : (∑ b, ((shape b).flags.length:ℚ))=s := by exact_mod_cast hf
  have heQ : (2:ℚ)*(∑ b, ((shape b).degree:ℚ))=D := by exact_mod_cast hEdges
  have hLocal (b : C) :
      ((shape b).flags.length:ℚ)+θ*((2:ℚ)*(shape b).degree) ≤
        (g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) (Fintype.card P):ℚ) := by
    rw [hShapes]
    exact g8_single_star_fibre_margin0245 (shape b) (Fintype.card P) W hR hW (hLegal b)
  have hPaid := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => hLocal b)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hfQ,heQ] at hPaid
  exact hPaid.trans hDPQ

/-- Strict occupied-chart budget on the original special source with
one normalized bridge. The ordinary graph has N−3 radial labels and
D−1 cross directions. Its loss and strict numeric margin are supplied,
not hypotheses. The single special-chart lower bound and genuine
same-form disjoint join still have to be supplied geometrically. -/
theorem g9_actual_special_bridge_occupied_budget0245
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (hr : M.rank = Fintype.card P) (hP : (M.submatrix row col).det ≠ 0)
    (part : ℕ → C) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (hD : G7OriginalDiagonal M X Y) (hS : G7OriginalBlockStar M part sel X Y)
    (cost : Fin s → ℕ) (h : G8GuardedLedger2342 M row col part sel X Y cost)
    (shape : C → G8SingleStarFibre0245) (t q N D : ℕ)
    (ht : 6≤t) (hq : 1≤q) (htq : q+2≤t)
    (ha : t+q+1≤Fintype.card I) (hab : Fintype.card I≤Fintype.card J)
    (hR : 2≤Fintype.card P) (hra : Fintype.card P≤Fintype.card I)
    (hNs : s=N-3) (hN : 3≤N) (hD0 : 1≤D)
    (hArea : N+D=Fintype.card I*Fintype.card J)
    (hDemand : (D:ℤ)=(q:ℤ)*((Fintype.card I:ℤ)+Fintype.card J-q-1))
    (hShapes : ∀ b, g8ActualFibreSelections0134 (s:=s) part sel b = (shape b).flags)
    (hLegal : ∀ b, (shape b).legal (max 3 q+1))
    (hEdges : 2*(∑ b, (shape b).degree)=D-1)
    (special actualCodim : ℚ)
    (hSpecial : min (4:ℚ) (Fintype.card P+1)≤special)
    (hJoin : (∑ i, (cost i:ℚ))+special≤actualCodim) :
    ((Fintype.card P*(Fintype.card I+Fintype.card J-Fintype.card P)-1 : ℕ):ℚ) <
      actualCodim := by
  classical
  let W := max 3 q+1
  let r := Fintype.card P
  let A := Fintype.card I
  let B := Fintype.card J
  let θ : ℚ := min 1 ((2*(r:ℚ)-1)/(2*W))
  let loss : ℚ := (D:ℚ)*(1-θ)
  let ordinary : ℚ := ∑ i, (cost i:ℚ)
  have hm := g9_actual_special_loss0245 t q A B r ht hq htq ha hab hR hra
  change (q:ℚ)*((A:ℚ)+B-q-1)*(1-θ) + (2-min ((r:ℚ)-1) 2) ≤
    ((A:ℚ)-r)*((B:ℚ)-r) at hm
  have hDemand' : (D:ℚ)=(q:ℚ)*((A:ℚ)+B-q-1) := by exact_mod_cast hDemand
  have hM : loss+(2-min ((r:ℚ)-1) 2) ≤ ((A:ℚ)-r)*((B:ℚ)-r) := by
    simpa only [loss,hDemand'] using hm
  have hRaw := g8_actual_special_guarded_margin0245 M row col hr hP part sel X Y hD hS
    cost h shape W (D-1) hR (by dsimp [W]; omega) hShapes hLegal hEdges
  change (s:ℚ)+θ*(↑(D-1):ℚ) ≤ ordinary at hRaw
  rw [hNs] at hRaw
  have hθ : θ≤1 := min_le_left _ _
  have hOrd : ((N-3:ℕ):ℚ)+((D-1:ℕ):ℚ)-loss ≤ ordinary := by
    rw [Nat.cast_sub hD0,Nat.cast_one] at hRaw ⊢
    dsimp [loss]
    nlinarith only [hRaw,hθ]
  exact g9_dp_disjoint_normalized_bridge_budget0027 A B r N D (by dsimp [r]; omega)
    hra (hra.trans hab) hN hD0 hArea loss ordinary special actualCodim hOrd hSpecial hJoin hM

#print axioms g8_actual_special_guarded_margin0245
#print axioms g9_actual_special_bridge_occupied_budget0245
end RectangularH3.ThirdG9
