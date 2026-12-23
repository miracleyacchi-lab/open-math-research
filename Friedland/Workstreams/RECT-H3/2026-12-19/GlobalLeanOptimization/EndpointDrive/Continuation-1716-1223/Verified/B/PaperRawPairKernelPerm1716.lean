import PaperRawPairKernelProbes1716

namespace RectangularH3.PaperPencil
open Matrix MvPolynomial Module LinearMap
noncomputable section

def paperRawPairPerm1716 {O : Type} {a b r : ℕ} (p : Fin r≃Fin r) :
    PaperRawPairVars1716 a b r O ≃ PaperRawPairVars1716 a b r O :=
  Equiv.sumCongr
    (Equiv.sumCongr (Equiv.prodCongr p (Equiv.refl _)) (Equiv.prodCongr p (Equiv.refl _)))
    (Equiv.prodCongr (Equiv.refl _) p)

def paperRawFPerm1716 {a b r : ℕ} (p : Fin r≃Fin r) :
    PaperRawFVars1716 a b r ≃ PaperRawFVars1716 a b r :=
  Equiv.prodCongr p (Equiv.refl _)

/-- Genuine original label permutation preserves rank and the kernel
equations simultaneously.  The restriction rank belongs to the
transported label, not an independent formal copy of K_i. -/
theorem paperRawPairKernelPerm1716 {O : Type} [Fintype O] {a b r : ℕ}
    (u : PaperRawPairVars1716 a b r O→ℂ) (F : PaperRawFVars1716 a b r→ℂ)
    (p : Fin r≃Fin r) :
    let u' := u ∘ paperRawPairPerm1716 p
    let F' := F ∘ paperRawFPerm1716 p
    ((paperRawKernelPoly1716 a b r O).map (eval u')).rank =
      ((paperRawKernelPoly1716 a b r O).map (eval u)).rank ∧
    (((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0 →
      ((paperRawKernelPoly1716 a b r O).map (eval u'))*ᵥF'=0) ∧
    ((paperRawSupportProbe1716 a b r O).map (eval (Sum.elim u' F'))).rank =
      ((paperRawSupportProbe1716 a b r O).map (eval (Sum.elim u F))).rank ∧
    ∀ i,((paperRawOwnerProbe1716 a b r O i).map (eval (Sum.elim u' F'))).rank =
      ((paperRawOwnerProbe1716 a b r O (p i)).map (eval (Sum.elim u F))).rank := by
  classical
  dsimp only
  let u' := u ∘ paperRawPairPerm1716 p
  let F' := F ∘ paperRawFPerm1716 p
  have hx : paperRawX1716 u'=paperRawX1716 u ∘ p := rfl
  have hy : paperRawY1716 u'=paperRawY1716 u ∘ p := rfl
  have hΓ : paperRawGamma1716 u'=(paperRawGamma1716 u).submatrix _root_.id p := rfl
  let eR := Equiv.sumCongr
    (Equiv.prodCongr p (Equiv.sumCongr p (Equiv.refl (Fin a⊕Fin b)))) (Equiv.refl (O×(Fin a×Fin b)))
  let eC := paperRawFPerm1716 (a:=a) (b:=b) p
  have hM : (paperRawKernelPoly1716 a b r O).map (eval u')=
      ((paperRawKernelPoly1716 a b r O).map (eval u)).submatrix eR eC := by
    rw [paperRawKernelPoly_eval1716,paperRawKernelPoly_eval1716,hx,hy,hΓ]
    exact paperLiteralGamma_permute1550 _ _ _ _
  refine ⟨?_,?_,?_,?_⟩
  · change ((paperRawKernelPoly1716 a b r O).map (eval u')).rank=_
    rw [hM,Matrix.rank_submatrix]
  · intro h
    change ((paperRawKernelPoly1716 a b r O).map (eval u'))*ᵥF'=0
    rw [hM,Matrix.submatrix_mulVec_equiv]
    have he : F' ∘ eC.symm=F := by
      funext j
      exact congrArg F (eC.apply_symm_apply j)
    rw [he,h]
    rfl
  · rw [paperRawSupportProbe_eval1716,paperRawSupportProbe_eval1716]
    change (paperLiteralSupport1550 (F ∘ Equiv.prodCongr p (Equiv.refl _))).rank=_
    rw [paperLiteralSupport_permute1550]
    change ((paperLiteralSupport1550 F).submatrix (Equiv.refl _) p).rank=_
    rw [Matrix.rank_submatrix]
  · intro i
    rw [paperRawOwnerProbe_eval1716,paperRawOwnerProbe_eval1716]
    change (RectangularH3.SharedSpine.rawPairNormalConstraint (paperRawX1716 u') (paperRawY1716 u') i*
      paperLiteralSupport1550 F').rank=_
    rw [hx,hy]
    change (RectangularH3.SharedSpine.rawPairNormalConstraint (paperRawX1716 u ∘ p) (paperRawY1716 u ∘ p) i*
      paperLiteralSupport1550 (F ∘ Equiv.prodCongr p (Equiv.refl _))).rank=_
    rw [paperLiteralRestriction_permute1550,Matrix.rank_submatrix]

#print axioms paperRawPairKernelPerm1716
end
end RectangularH3.PaperPencil
