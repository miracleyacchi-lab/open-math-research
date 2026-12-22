import X2CotypePhysicalTargetPoint1419
import X2CotypeActualAdmit1419

namespace RectangularH3.X2
open Matrix MvPolynomial

variable {K σ N I I₁ I₂ C₁ C₂ C₃ : Type*} [Field K]
  [Fintype N] [DecidableEq N]
  [Fintype I] [Fintype I₁] [Fintype I₂]
  [DecidableEq I] [DecidableEq I₁] [DecidableEq I₂]
  [Fintype C₁] [Fintype C₂] [Fintype C₃]
  [DecidableEq C₁] [DecidableEq C₂] [DecidableEq C₃]

local notation "F" => (C₁ ⊕ C₂ ⊕ C₃)

 /-- Consume the true cotype intersection banks under one common raw evaluation
and read back the exact original owner matrix from the same source basis.
The source slots are constrained by the actual physical preimages, not by
unrelated target vectors. -/
theorem x2_cotype_original_banks_admit1419
    (A : Matrix N I (MvPolynomial σ K))
    (B : Matrix N I₁ (MvPolynomial σ K))
    (C : Matrix N I₂ (MvPolynomial σ K))
    (x : σ → K) (J : Matrix N F K) (S : Matrix F F K) (hS : S.det ≠ 0)
    (W Out : Submodule K (F → K))
    (hw : ∀ i : C₁, S.col (Sum.inl i) ∈ W)
    (ho : ∀ i : C₂, S.col (Sum.inr (Sum.inl i)) ∈ Out) :
    let U := LinearMap.range (A.map (eval x)).mulVecLin
    let UN := LinearMap.range (B.map (eval x)).mulVecLin
    let UO := LinearMap.range (C.map (eval x)).mulVecLin
    let Nxt := (cotypeUniversalIntersection1352 A B).map (eval x)
    let O := (cotypeUniversalIntersection1352 A C).map (eval x)
    U ⊔ UN = ⊤ → U ⊔ UO = ⊤ →
    LinearMap.range J.mulVecLin ≤ U →
    (UN.mkQ.comp J.mulVecLin).ker = W →
    (UO.mkQ.comp J.mulVecLin).ker = Out →
    ∃ X Y Z, cotypeTarget1419 Nxt O (A.map (eval x)) X Y Z * S.adjugate = J := by
  intro U UN UO Nxt O hp₁ hp₂ hU hW hO
  have hspanN : LinearMap.range Nxt.mulVecLin = U ⊓ UN :=
    cotype_physical_target_point1419 A B x hp₁
  have hspanO : LinearMap.range O.mulVecLin = U ⊓ UO :=
    cotype_physical_target_point1419 A C x hp₂
  have own (j : F) : J.mulVec (S.col j) ∈ U := hU ⟨S.col j,rfl⟩
  refine x2_cotype_actual_admit1419 Nxt O (A.map (eval x)) S hS J ?_ ?_
    (fun i => own (Sum.inr (Sum.inr i)))
  · intro i
    rw [hspanN]
    have hc : S.col (Sum.inl i) ∈ (UN.mkQ.comp J.mulVecLin).ker := hW.symm ▸ hw i
    exact ⟨own _,(Submodule.Quotient.mk_eq_zero UN).mp hc⟩
  · intro i
    rw [hspanO]
    have hc : S.col (Sum.inr (Sum.inl i)) ∈ (UO.mkQ.comp J.mulVecLin).ker := hO.symm ▸ ho i
    exact ⟨own _,(Submodule.Quotient.mk_eq_zero UO).mp hc⟩

#print axioms x2_cotype_original_banks_admit1419
end RectangularH3.X2
