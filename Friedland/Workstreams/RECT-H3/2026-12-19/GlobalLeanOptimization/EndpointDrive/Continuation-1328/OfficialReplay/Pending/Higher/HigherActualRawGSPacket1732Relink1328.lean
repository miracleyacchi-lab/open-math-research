import HigherActualRawFrameDimGS1732
import HigherActualGaugedRawReference1703Relink1328

namespace RectangularH3.LowDeficit
open Matrix Module LinearMap MvPolynomial
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open RectangularH3.FiveCorePoles.Cotangent

/-- The raw GS with all pair dimensions, packaged without elaborating
the entire existential telescope at each chained consumer. -/
structure HigherActualRawGS1732
    {Z : Type} {a b r k E f : ℕ} (pa : Fin a) (pb : Fin b)
    (vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z)
    (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ) where
  mkLabel : Fin k ↪ Fin r
  dualCoord : Matrix (Fin E) (Fin a × Fin b) ℂ
  er : Fin k → Fin (r+(a-1)+(b-1)) ⊕ Fin 2 ≃ MarkPairArm a b r
  ec : Fin k → Fin (r+(a-1)+(b-1)) ⊕ Fin f ≃ Fin a × Fin b
  GS : MvPolynomial Z ℂ
  nonzero : GS ≠ 0
  read :
    let p := r+(a-1)+(b-1)
    let X v (i : Fin r) (j : Fin a) := v (vars (.inl (i,j)))
    let Y v (i : Fin r) (j : Fin b) := v (vars (.inr (i,j)))
    ∀ v : Z → ℂ, eval v GS ≠ 0 →
          (∀ i, X v i pa ≠ 0 ∧ Y v i pb ≠ 0) ∧
          finrank ℂ (radialSpan (X v) (Y v)) = r ∧
          (∀ i, finrank ℂ (LinearMap.range
            ((((radialSpan (X v) (Y v)).mkQ).comp (pairDLinear (X v i) (Y v i))).comp
              (rawPairZeroChart pa pb).subtype)) = (a-1)+(b-1)) ∧
          ∃ A : Fin k → Matrix (Fin p ⊕ Fin f) (Fin f) ℂ,
          (∀ i, LinearMap.range (A i).mulVecLin =
            LinearMap.ker ((rawPairNormalConstraint (X v) (Y v) (mkLabel i)).submatrix
              (er i) (ec i)).mulVecLin) ∧
          eval (fun t => (dualCoord.submatrix _root_.id (ec t.1) * A t.1) t.2.1 t.2.2) Q ≠ 0

/-- Consume the *same* normalized quotient and its actual hit without
choosing another raw roster between GS and the pair-dimension guard. -/
theorem higher_actual_normalized_to_GS_packet1732
    {I K Z : Type} {k B E a b r f : ℕ} [Fintype I] [DecidableEq (Fin k ⊕ I)]
    (G : Fin k ⊕ I → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (C : Fin k ⊕ I → (Fin k → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (hOnto : Function.Surjective (higher_t0_quotient G C))
    (Bn : Basis K ℂ (LinearMap.ker (higher_t0_quotient G C))) (emb : Fin k ↪ K)
    (hMn : ∀ i, (Bn (emb i)).val =
      (0,thirdPureRow (Pi.single (.inl i) 1) (Pi.single i 1)))
    (hPn : ∀ t, ∃ (x : Fin k ⊕ I → ℂ) (u : Fin B → ℂ) (y : Fin k → ℂ),
      (Bn t).val = (thirdPureRow x u,thirdPureRow x y))
    (ex : Fin k ⊕ I ≃ Fin a) (ey : Fin k ⊕ Fin B ≃ Fin b)
    (hDim : r+E = a*b) (hEF : (a-1)+(b-1)+f = E)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 0 < k) (pa : Fin a) (pb : Fin b)
    (vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z)
    (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ)
    (P : MvPolynomial (HigherCellAtom (Fin k) I (Fin B) E) ℂ)
    (hRead : ∀ z : HigherCellAtom (Fin k) I (Fin B) E → ℂ, eval z P ≠ 0 →
      ∃ N : Fin k → Matrix (Fin E) (Fin f) ℂ,
        eval (fun t => N t.1 t.2.1 t.2.2) Q ≠ 0 ∧
        ∀ i, LinearMap.range (N i).mulVecLin =
          LinearMap.ker (higherRetainedRows (fun x j => z (x,j)) i).mulVecLin)
    (g : Fin k → (Fin B → ℂ) ≃ₗ[ℂ] (Fin B → ℂ))
    (hHit : eval (fun (q,t) => match q with
        | .inl (i,j) => G (.inl i) (g i (Pi.single j 1)) t
        | .inr (.inl (i,j)) => C (.inr i) (Pi.single j 1) t
        | .inr (.inr l) => C (.inl l.val.1) (Pi.single l.val.2 1) t) P ≠ 0) :
    Nonempty (HigherActualRawGS1732 pa pb vars Q) := by
  have useCoords := @higher_actual_gauged_raw_reference1703
    I (Fin B) K k a b E r f ‹Fintype I› (inferInstance : Fintype (Fin B))
    (inferInstance : DecidableEq (Fin B)) ‹DecidableEq (Fin k ⊕ I)› ex ey
  have useActual := useCoords G C
  have useBasis := useActual hOnto Bn emb
  have useRoster := useBasis hMn hPn
  have useRead := useRoster hDim hEF Q P hRead g
  obtain ⟨x,y,mk,D,Fr,hI,hK,hN⟩ := useRead (by
    convert hHit using 1
    apply congrArg (fun f => eval f P)
    funext q
    rcases q with ⟨⟨i,j⟩ | (⟨i,j⟩ | l),t⟩ <;> rfl)
  obtain ⟨mk',D',er,ec,GS,hGS,hval⟩ := @higher_actual_raw_frame_dim_GS1732 Z a b E r k f
    hDim hEF ha hb hk pa pb vars x y mk D Fr hI hK Q hN
  exact ⟨⟨mk',D',er,ec,GS,hGS,hval⟩⟩

#print axioms higher_actual_normalized_to_GS_packet1732
end RectangularH3.LowDeficit
