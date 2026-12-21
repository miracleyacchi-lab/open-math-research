import HigherActualRawGS1703

namespace RectangularH3.SharedSpine.Literal
open Module Matrix LinearMap MvPolynomial

/-- The original pair-dimensional guard and the original Schubert test
are obtained from precisely one actual raw frame. Same variables and
all marked rows are preserved for the maximum contact consumer. -/
theorem higher_actual_raw_frame_dim_GS1732
    {Z : Type} {a b E r k f : ℕ}
    (hDim : r+E=a*b) (hEF : (a-1)+(b-1)+f=E)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 0 < k) (pa : Fin a) (pb : Fin b)
    (vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (mk : Fin k ↪ Fin r)
    (D : Matrix (Fin E) (Fin a × Fin b) ℂ)
    (Fr : Fin k → Matrix (Fin a × Fin b) (Fin f) ℂ)
    (hI : ∀ i, Function.Injective (Fr i).mulVec)
    (hK : ∀ i, LinearMap.range (Fr i).mulVecLin =
      LinearMap.ker (rawPairNormalConstraint x y (mk i)).mulVecLin)
    (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ)
    (hN : eval (fun t => (D * Fr t.1) t.2.1 t.2.2) Q ≠ 0) :
    let p := r+(a-1)+(b-1)
    let X v (i : Fin r) (j : Fin a) := v (vars (.inl (i,j)))
    let Y v (i : Fin r) (j : Fin b) := v (vars (.inr (i,j)))
    ∃ (mk : Fin k ↪ Fin r)
      (D : Matrix (Fin E) (Fin a × Fin b) ℂ)
      (er : Fin k → Fin p ⊕ Fin 2 ≃ MarkPairArm a b r)
      (ec : Fin k → Fin p ⊕ Fin f ≃ Fin a × Fin b)
      (GS : MvPolynomial Z ℂ), GS ≠ 0 ∧
        ∀ v : Z → ℂ, eval v GS ≠ 0 →
          (∀ i, X v i pa ≠ 0 ∧ Y v i pb ≠ 0) ∧
          finrank ℂ (radialSpan (X v) (Y v)) = r ∧
          (∀ i, finrank ℂ (LinearMap.range
            ((((radialSpan (X v) (Y v)).mkQ).comp (pairDLinear (X v i) (Y v i))).comp
              (rawPairZeroChart pa pb).subtype)) = (a-1)+(b-1)) ∧
          ∃ A : Fin k → Matrix (Fin p ⊕ Fin f) (Fin f) ℂ,
          (∀ i, LinearMap.range (A i).mulVecLin =
            LinearMap.ker ((rawPairNormalConstraint (X v) (Y v) (mk i)).submatrix
              (er i) (ec i)).mulVecLin) ∧
          eval (fun t => (D.submatrix _root_.id (ec t.1) * A t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  dsimp only
  have hd : r+(a-1)+(b-1)+f=a*b := by omega
  obtain ⟨er,ec,GS,hGS,hReadGS⟩ :=
    higher_actual_raw_GS1703 ha hb hd vars x y mk D Fr hI hK Q hN
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨pr,pc,hPc⟩ := actual_reference_pivots_from_kernel_frame
    x y (mk i) (Fr i) (hI i) (hK i) hd
  obtain ⟨GD,hGD,hReadGD⟩ := actual_all_pair_dimensions_guard vars (mk i)
    pa pb x y pr pc hPc
  refine ⟨mk,D,er,ec,GS*GD,mul_ne_zero hGS hGD,?_⟩
  intro v hv
  rw [map_mul,mul_ne_zero_iff] at hv
  obtain ⟨hnz,hRad,hPair⟩ := hReadGD v hv.2
  exact ⟨hnz,hRad,hPair,hReadGS v hv.1⟩

#print axioms higher_actual_raw_frame_dim_GS1732
end RectangularH3.SharedSpine.Literal
