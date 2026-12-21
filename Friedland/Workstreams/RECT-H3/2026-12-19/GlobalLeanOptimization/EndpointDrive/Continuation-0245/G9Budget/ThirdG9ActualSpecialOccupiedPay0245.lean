import ThirdG9ActualSpecialOccupied0245

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C] {s : ℕ}

/-- Exact occupied-chart payment of the special-source bridge, in the
natural-number form consumed by `g9_joined_occupied_projector0245`.
The geometric joined charts (ordinary old base plus the single special
extension) justify charging this additional number exactly once. -/
theorem g9_actual_special_bridge_occupied_pay0245
    (r : ℕ) (part : ℕ → C) (sel : ℕ → Prop)
    (shape : C → G8SingleStarFibre0245) (t q N D : ℕ)
    (ht : 6≤t) (hq : 1≤q) (htq : q+2≤t)
    (ha : t+q+1≤Fintype.card I) (hab : Fintype.card I≤Fintype.card J)
    (hR : 2≤r) (hra : r≤Fintype.card I)
    (hNs : s=N-3) (hN : 3≤N) (hD0 : 1≤D)
    (hArea : N+D=Fintype.card I*Fintype.card J)
    (hDemand : (D:ℤ)=(q:ℤ)*((Fintype.card I:ℤ)+Fintype.card J-q-1))
    (hShapes : ∀ b, g8ActualFibreSelections0134 (s:=s) part sel b = (shape b).flags)
    (hLegal : ∀ b, (shape b).legal (max 3 q+1))
    (hEdges : 2*(∑ b, (shape b).degree)=D-1) :
    ∀ (M : Matrix I J K) (X : Fin s → I → K) (Y : Fin s → J → K)
      (V : Fin 3 → I → K) (W : Fin 2 → J → K),
      M.rank = r → G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y →
      (∀ i : Fin 3, dotProduct (V i) (M.mulVec (W 0))=0) →
      dotProduct (M.vecMul (V 2)) (W 1)=0 →
      ∀ (a : K), a≠0 → ∀ (row : Fin r ↪ I) (col : Fin r ↪ J) (cost : Fin s → ℕ),
        ((a • M).submatrix row col).det ≠ 0 →
        G8GuardedLedger2342 (a • M) row col part sel X Y cost →
        r*(Fintype.card I+Fintype.card J-r)-1 < (∑ j, cost j)+min 4 (r+1) := by
  classical
  intro M X Y _ _ hRank hD hS _ _ a ha0 row col cost hP hLedger
  have hR' : (a • M).rank = Fintype.card (Fin r) := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero ha0),hRank,
      Fintype.card_fin]
  have hD' : G7OriginalDiagonal (a • M) X Y := by
    intro i
    rw [Matrix.smul_mulVec,dotProduct_smul,hD i,smul_zero]
  have hS' : G7OriginalBlockStar (a • M) part sel X Y := by
    intro i j hij hi hp
    obtain ⟨h1,h2⟩ := hS i j hij hi hp
    constructor
    · rw [Matrix.smul_mulVec,dotProduct_smul,h1,smul_zero]
    · rw [Matrix.smul_mulVec,dotProduct_smul,h2,smul_zero]
  let cost0 : ℚ := ∑ i,(cost i:ℚ)
  let s0 : ℚ := min 4 ((r:ℚ)+1)
  have hs0 : min (4:ℚ) (Fintype.card (Fin r)+1) ≤ s0 := by simp [s0]
  have hh := g9_actual_special_bridge_occupied_budget0245 (a • M) row col hR' hP
    part sel X Y hD' hS' cost hLedger shape t q N D ht hq htq ha hab
    (by simpa only [Fintype.card_fin] using hR) (by simpa only [Fintype.card_fin] using hra)
    hNs hN hD0 hArea hDemand hShapes hLegal hEdges s0 (cost0+s0) hs0 le_rfl
  simp only [Fintype.card_fin] at hh
  change ((r*(Fintype.card I+Fintype.card J-r)-1:ℕ):ℚ) < cost0+s0 at hh
  exact_mod_cast (show ((r*(Fintype.card I+Fintype.card J-r)-1:ℕ):ℚ) <
    (((∑ j, cost j)+min 4 (r+1):ℕ):ℚ) by
      push_cast
      exact hh)

#print axioms g9_actual_special_bridge_occupied_pay0245
end RectangularH3.ThirdG9
