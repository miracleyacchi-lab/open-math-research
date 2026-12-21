import ThirdG8ActualGuardedBook0134
import ThirdG8DPOriginalProjection0027

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C]

/-- Finite original-coordinate exceptional polynomial for every
occupied ordinary-chart at this rank, conditional only on the *numeric*
DP margin of the actual ordered donor partition. The original ledger,
its old-span rank caps, and same-fibre books are constructed. -/
theorem g8_actual_ordinary_projector_of_dp_margin0134
    (r s : ℕ) (hr : 0<r) (part : ℕ → C) (sel : ℕ → Prop)
    (Gate : Matrix I J K → (Fin s → I → K) → (Fin s → J → K) → Prop)
    (hStrict : r * (Fintype.card I + Fintype.card J-r) - 1 <
      ∑ b, g8RankDP0027 (g8ActualFibreSelections0134 (s:=s) part sel b) r) :
    let n := s * (Fintype.card I + Fintype.card J)
    ∃ (e : ((Fin s × I) ⊕ (Fin s × J)) ≃ Fin n)
      (Q : MvPolynomial (Fin n) K), Q ≠ 0 ∧
      ∀ (M : Matrix I J K) X Y,
        M.rank = r → G7OriginalDiagonal M X Y → G7OriginalBlockStar M part sel X Y → Gate M X Y →
        eval (fun i => Sum.elim (fun p : Fin s × I => X p.1 p.2)
          (fun p : Fin s × J => Y p.1 p.2) (e.symm i)) Q = 0 := by
  classical
  apply g8_dp_original_ordinary_projector0027 r hr s part sel
    (g8ActualFibreSelections0134 (s:=s) part sel) Gate _ hStrict
  intro M X Y hR hD hS _ a ha row col cost hPivot hLedger b
  have hra : (a • M).rank = Fintype.card (Fin r) := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero ha),hR,Fintype.card_fin]
  have hd' : G7OriginalDiagonal (a • M) X Y := by
    intro i
    rw [Matrix.smul_mulVec,dotProduct_smul,hD i,smul_zero]
  have hs' : G7OriginalBlockStar (a • M) part sel X Y := by
    intro i j hij hi hp
    obtain ⟨h1,h2⟩ := hS i j hij hi hp
    constructor
    · rw [Matrix.smul_mulVec,dotProduct_smul,h1,smul_zero]
    · rw [Matrix.smul_mulVec,dotProduct_smul,h2,smul_zero]
  simpa only [Fintype.card_fin] using
    g8_guarded_actual_book0134 (a • M) row col hra hPivot part sel X Y hd' hs' cost hLedger b

#print axioms g8_actual_ordinary_projector_of_dp_margin0134
end RectangularH3.ThirdG9
