import SeedFamily

/-! Eliminate the fixed core equations before testing the last minor.
No numerical basis is trusted. Surjectivity of the stacked square minor
follows from surjectivity on the two smaller blocks. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
open Matrix HeadCoreFiniteKernel LiteralParameterGlue
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
local instance corePrime : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
variable {s q r c n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eliminate_core (C : Matrix (Fin s) (Fin c) F)
    (R : Fin q → Matrix (Fin r) (Fin c) F)
    (split : ι ⊕ Fin n ≃ Fin c)
    (top : ι → Fin s) (bot : Fin n → Fin q × Fin r)
    (P : Matrix (Fin c) (ι) F) (K : Matrix (Fin c) (Fin n) F)
    (hp : IsUnit (C.submatrix top id * P))
    (hk : C.submatrix top id * K = 0)
    (hr : IsUnit ((reduced C R).submatrix (fun i => Sum.inr (bot i)) id * K)) :
    ∃ e : Fin c → Fin s ⊕ Fin q × Fin r, IsUnit ((reduced C R).submatrix e id) := by
  let e : Fin c → Fin s ⊕ Fin q × Fin r := fun i =>
    Sum.elim (fun x => Sum.inl (top x)) (fun x => Sum.inr (bot x)) (split.symm i)
  refine ⟨e,Matrix.mulVec_surjective_iff_isUnit.mp ?_⟩
  intro y
  let A := C.submatrix top id
  let B := (reduced C R).submatrix (fun i => Sum.inr (bot i)) id
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hp
    (fun i => y (split (.inl i)))
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hr
    ((fun i => y (split (.inr i))) - B *ᵥ (P *ᵥ x))
  let v := P *ᵥ x + K *ᵥ z
  have hA : A *ᵥ v = fun i => y (split (.inl i)) := by
    unfold A v
    rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,hk,zero_mulVec,add_zero]
    exact hx
  have hB : B *ᵥ v = fun i => y (split (.inr i)) := by
    unfold v
    rw [mulVec_add,mulVec_mulVec z]
    exact (eq_sub_iff_add_eq'.mp hz)
  refine ⟨v,?_⟩
  funext i
  obtain ⟨j,rfl⟩:=split.surjective i
  rcases j with j|j
  · change reduced C R (e (split (.inl j))) ⬝ᵥ v = _
    rw [show e (split (.inl j))=Sum.inl (top j) by simp [e]]
    exact congrFun hA j
  · change reduced C R (e (split (.inr j))) ⬝ᵥ v = _
    rw [show e (split (.inr j))=Sum.inr (bot j) by simp [e]]
    exact congrFun hB j
#print axioms eliminate_core
end
end ResearchVerification.Friedland.SquareH2.PivotWitness
