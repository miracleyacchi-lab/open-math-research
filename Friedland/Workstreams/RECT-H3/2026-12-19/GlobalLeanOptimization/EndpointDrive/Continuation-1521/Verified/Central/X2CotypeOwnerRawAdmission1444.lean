import X2CotypeOwnerAssignment1444
import X2CotypeOriginalBanksAdmit1419

namespace RectangularH3.X2
open Matrix MvPolynomial

variable {K σ N B T J A D U E H V₁ V₂ V₃ : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype N] [DecidableEq N]
  [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]

local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H V₁ V₂ V₃

/-- The exact new point changes only target coefficients, leaving every
original slope, speed, unused label and physical source entry untouched. -/
def x2SetCotypeOwnerTarget1444 (t : Slot → K)
    (X : Matrix V₁ A K) (Y : Matrix V₂ (D ⊕ U) K) (Z : Matrix V₃ E K) : Slot → K
  | .nxtCoef i j => X i j
  | .outCoef i j => Y i j
  | .ownCoef i j => Z i j
  | j => t j

/-- Direct chart admission of the physical original owner frame with
the full Out preimage. The profile cannot be built by choosing a separate
frame on independently evaluated pair intersections. -/
theorem x2_cotype_owner_raw_admission1444
    (t : CotypeOwnerSlot1444 B T J A D U E H
      ((N ↪ (V₃ ⊕ V₁)) × (V₃ ⊕ V₁)) ((N ↪ (V₃ ⊕ V₂)) × (V₃ ⊕ V₂)) V₃ → K)
    (star : T) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Own : Matrix N V₃ (MvPolynomial σ K))
    (Next : Matrix N V₁ (MvPolynomial σ K))
    (Out : Matrix N V₂ (MvPolynomial σ K))
    (x : σ → K) (M : Matrix N F K)
    (W O : Submodule K (F → K)) :
    let S := cotypeOwnerSource1444 t star e
    let U₀ := LinearMap.range (Own.map (eval x)).mulVecLin
    let UN := LinearMap.range (Next.map (eval x)).mulVecLin
    let UO := LinearMap.range (Out.map (eval x)).mulVecLin
    let NB := (cotypeUniversalIntersection1352 Own Next).map (eval x)
    let OB := (cotypeUniversalIntersection1352 Own Out).map (eval x)
    S.det ≠ 0 → U₀ ⊔ UN = ⊤ → U₀ ⊔ UO = ⊤ → LinearMap.range M.mulVecLin ≤ U₀ →
    (UN.mkQ.comp M.mulVecLin).ker = W →
    (UO.mkQ.comp M.mulVecLin).ker = O →
    (∀ i : A, S.col (e.symm (Sum.inl i)) ∈ W) →
    (∀ i : D ⊕ U, S.col (e.symm (Sum.inr (Sum.inl i))) ∈ O) →
    ∃ X Y Z,
      let t' := x2SetCotypeOwnerTarget1444 t X Y Z
      cotypeOwnerSource1444 t' star e = S ∧
      cotypeOwnerFrame1444 t' star e NB OB (Own.map (eval x)) = M := by
  intro S U₀ UN UO NB OB hS hPN hPO hR hW hO hw ho
  -- Work directly with S and its original label equivalence. Each prescribed
  -- target block is recovered by the actual physical bank coefficient lemma.
  have hN : LinearMap.range NB.mulVecLin = U₀ ⊓ UN :=
    cotype_physical_target_point1419 Own Next x hPN
  have hB : LinearMap.range OB.mulVecLin = U₀ ⊓ UO :=
    cotype_physical_target_point1419 Own Out x hPO
  have own (j : F) : M.mulVec (S.col j) ∈ U₀ := hR ⟨S.col j,rfl⟩
  obtain ⟨X,hX,hread⟩ := x2_actual_bank_coefficient1419 S hS M NB (e.symm ∘ Sum.inl)
    (fun i => by
      rw [hN]
      have hm : S.col (e.symm (Sum.inl i)) ∈ (UN.mkQ.comp M.mulVecLin).ker := hW.symm ▸ hw i
      exact ⟨own _,(Submodule.Quotient.mk_eq_zero UN).mp hm⟩)
  obtain ⟨Y,hY,_⟩ := x2_actual_bank_coefficient1419 S hS M OB
    (e.symm ∘ Sum.inr ∘ Sum.inl) (fun i => by
      rw [hB]
      have hm : S.col (e.symm (Sum.inr (Sum.inl i))) ∈ (UO.mkQ.comp M.mulVecLin).ker := hO.symm ▸ ho i
      exact ⟨own _,(Submodule.Quotient.mk_eq_zero UO).mp hm⟩)
  obtain ⟨Z,hZ,_⟩ := x2_actual_bank_coefficient1419 S hS M (Own.map (eval x))
    (e.symm ∘ Sum.inr ∘ Sum.inr) (fun i => own (e.symm (Sum.inr (Sum.inr i))))
  refine ⟨X,Y,Z,rfl,?_⟩
  change (cotypeTarget1419 NB OB (Own.map (eval x)) X Y Z).submatrix id e * S.adjugate = M
  have hT : (cotypeTarget1419 NB OB (Own.map (eval x)) X Y Z).submatrix id e =
        S.det⁻¹ • (M * S) := by
    unfold cotypeTarget1419
    rw [hX,hY,hZ]
    ext i j
    rcases he : e j with (v|((v|v)|v))
    all_goals
      have hE := (congrArg e.symm he).symm.trans (e.symm_apply_apply j)
      simp only [Matrix.submatrix_apply,id_eq,he,Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr,Function.comp_apply,hE]
  rw [hT,hread]

#print axioms x2_cotype_owner_raw_admission1444
end RectangularH3.X2
