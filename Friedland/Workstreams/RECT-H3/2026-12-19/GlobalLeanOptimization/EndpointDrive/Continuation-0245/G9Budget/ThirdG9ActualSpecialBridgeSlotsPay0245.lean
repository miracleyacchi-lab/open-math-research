import ThirdG9ActualBridgeFloorPlacement0245
import ThirdG9ActualSpecialOccupiedPay0245

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C] {s : ℕ}

/-- Literal original slots for an odd-demand special recipient. The
same slot family is chosen once, before the rank, the test matrix and
its pivot chart. With the dimensions of the owner quotient and the
eligible original donor fibres supplied, no numerical budget margin
remains in this branch. -/
theorem g9_actual_special_bridge_slots_pay0245
    (part : ℕ → C) (a b t L q R v : ℕ) (eligible : Fin v ↪ C)
    (hFour : 4*t≤L) (hL : L+2=a+b) (hA : 2*t+1≤a) (hAB : a≤b)
    (hGap : R+t*(L-t+1)=a*b)
    (ht : 6≤t) (hq : 1≤q) (htq : q≤t-2)
    (hSizeI : Fintype.card I=a-(t-q)) (hSizeJ : Fintype.card J=b-(t-q))
    (hCount : s=(R-(t-q))-3) (hN : t-q+3≤R)
    (hEligible : ∀ i, t≤g8LiteralFibreLength0245 s part (eligible i))
    (hv : (L-t+1)/2≤v) (hOdd : q*(L-2*t+q+1)%2=1) :
    ∃ slot : G8OriginalStarPlacement0245 s part,
      ∀ (r : ℕ), 2≤r → r≤Fintype.card I →
      ∀ (M : Matrix I J K) (X : Fin s → I → K) (Y : Fin s → J → K)
        (V : Fin 3 → I → K) (W : Fin 2 → J → K),
        M.rank = r → G7OriginalDiagonal M X Y →
        G7OriginalBlockStar M part (g8_original_star_selector0245 part slot) X Y →
        (∀ i : Fin 3, dotProduct (V i) (M.mulVec (W 0))=0) →
        dotProduct (M.vecMul (V 2)) (W 1)=0 →
        ∀ (u : K), u≠0 → ∀ (row : Fin r ↪ I) (col : Fin r ↪ J) (cost : Fin s → ℕ),
          ((u • M).submatrix row col).det ≠ 0 →
          G8GuardedLedger2342 (u • M) row col part
            (g8_original_star_selector0245 part slot) X Y cost →
          r*(Fintype.card I+Fintype.card J-r)-1 < (∑ j, cost j)+min 4 (r+1) := by
  classical
  let N := R-(t-q)
  let H := L-2*t+q+1
  let D := q*H
  let A := Fintype.card I
  let B := Fintype.card J
  have hAB' : A≤B := by change Fintype.card I≤Fintype.card J; omega
  have hA' : t+q+1≤A := by dsimp [A]; omega
  have hA0 : (A:ℤ)=(a:ℤ)-(t-q:ℤ) := by
    dsimp only [A]
    rw [hSizeI,Nat.cast_sub (by omega : t-q≤a),Nat.cast_sub (by omega : q≤t)]
  have hB0 : (B:ℤ)=(b:ℤ)-(t-q:ℤ) := by
    dsimp only [B]
    rw [hSizeJ,Nat.cast_sub (by omega : t-q≤b),Nat.cast_sub (by omega : q≤t)]
  have hN0 : (N:ℤ)=(R:ℤ)-(t-q:ℤ) := by
    dsimp only [N]
    rw [Nat.cast_sub (by omega : t-q≤R),Nat.cast_sub (by omega : q≤t)]
  have hD' : (D:ℤ)=(q:ℤ)*((A:ℤ)+B-q-1) := by
    have hH : (H:ℤ)=(A:ℤ)+B-q-1 := by dsimp [H]; omega
    dsimp [D]
    rw [hH]
  have hG := g9_actual_special_budget0245 (a:ℤ) (b:ℤ) (L:ℤ) (t:ℤ) (q:ℤ) (R:ℤ)
    (by omega) (by
      have h := congrArg (fun n : ℕ => (n:ℤ)) hGap
      push_cast [Nat.cast_sub (by omega : t≤L)] at h
      exact h)
  change ((R:ℤ)-(t-q))+(q:ℤ)*(((a:ℤ)-(t-q))+((b:ℤ)-(t-q))-q-1)=
    ((a:ℤ)-(t-q))*((b:ℤ)-(t-q)) at hG
  rw [←hN0,←hA0,←hB0,←hD'] at hG
  have hArea : N+D=A*B := by exact_mod_cast hG
  have hN' : 3≤N := by dsimp [N]; omega
  have hD0 : 1≤D := by
    change D%2=1 at hOdd
    by_contra h
    have hz : D=0 := by omega
    simp [hz] at hOdd
  obtain ⟨slot,hs,hLegal,hEdges⟩ := g9_original_special_bridge_placement0245
    part t L q v eligible hEligible ht hFour hq htq hv hOdd
  refine ⟨slot,?_⟩
  intro r hr hrA
  exact g9_actual_special_bridge_occupied_pay0245 r part
    (g8_original_star_selector0245 part slot) (g8_original_star_shape0245 part slot)
    t q N D ht hq (by omega) hA' hAB' hr hrA hCount hN' hD0 hArea hD'
    hs hLegal hEdges

#print axioms g9_actual_special_bridge_slots_pay0245
end RectangularH3.ThirdG9
