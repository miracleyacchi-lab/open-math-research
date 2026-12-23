import PaperLiteralGammaFamily1550

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap RectangularH3.SharedSpine
noncomputable section

/-- Label permutations act on both the original pair constraints and
Gamma. The literal entire kernel matrix changes only by row and
column permutations. -/
theorem paperLiteralGamma_permute1550 {a b r : ℕ} {O : Type}
    (x : Fin r→Fin a→ℂ) (y : Fin r→Fin b→ℂ) (Γ : Matrix O (Fin r) ℂ)
    (p : Fin r≃Fin r) :
    paperLiteralGamma1550 (x ∘ p) (y ∘ p) (Γ.submatrix _root_.id p)=
      (paperLiteralGamma1550 x y Γ).submatrix
        (Equiv.sumCongr (Equiv.prodCongr p (Equiv.sumCongr p (Equiv.refl _))) (Equiv.refl _))
        (Equiv.prodCongr p (Equiv.refl _)) := by
  classical
  ext row col
  rcases row with ⟨i,t⟩|⟨o,t⟩
  · rcases t with j | a' | b' <;>
      simp [paperLiteralGamma1550,rawPairNormalConstraint,Matrix.submatrix_apply]
  · simp [paperLiteralGamma1550,Matrix.submatrix_apply]

def paperLiteralSupport1550 {K : Type} {a b r : ℕ}
    (F : Fin r×(Fin a×Fin b)→K) : Matrix (Fin a×Fin b) (Fin r) K :=
  fun t i=>F (i,t)

theorem paperLiteralSupport_permute1550 {a b r : ℕ}
    (F : Fin r×(Fin a×Fin b)→ℂ) (p : Fin r≃Fin r) :
    paperLiteralSupport1550 (F ∘ Equiv.prodCongr p (Equiv.refl _))=
      (paperLiteralSupport1550 F).submatrix _root_.id p := rfl

theorem paperLiteralRestriction_permute1550 {a b r : ℕ}
    (x : Fin r→Fin a→ℂ) (y : Fin r→Fin b→ℂ)
    (F : Fin r×(Fin a×Fin b)→ℂ) (p : Fin r≃Fin r) (i : Fin r) :
    rawPairNormalConstraint (x ∘ p) (y ∘ p) i *
      paperLiteralSupport1550 (F ∘ Equiv.prodCongr p (Equiv.refl _)) =
      (rawPairNormalConstraint x y (p i)*paperLiteralSupport1550 F).submatrix
        (Equiv.sumCongr p (Equiv.refl _)) p := by
  classical
  have h : rawPairNormalConstraint (x ∘ p) (y ∘ p) i =
      (rawPairNormalConstraint x y (p i)).submatrix
        (Equiv.sumCongr p (Equiv.refl _)) _root_.id := by
    ext row col
    rcases row with j | a' | b' <;> rfl
  rw [h,paperLiteralSupport_permute1550]
  exact (Matrix.submatrix_mul _ _ _ _root_.id _ Function.bijective_id).symm

/-- Rank of the restriction of the original full support to the
original pair normal equations. This determines the physical
intersection dimension g, regardless of chosen quotient coordinates. -/
theorem paperLiteralRestriction_dim1550 {a b r : ℕ}
    (x : Fin r→Fin a→ℂ) (y : Fin r→Fin b→ℂ)
    (F : Fin r×(Fin a×Fin b)→ℂ) (i : Fin r) :
    let P := LinearMap.range (paperLiteralSupport1550 F).mulVecLin
    let K := LinearMap.ker (rawPairNormalConstraint x y i).mulVecLin
    (rawPairNormalConstraint x y i*paperLiteralSupport1550 F).rank+
      finrank ℂ (K⊓P : Submodule ℂ (Fin a×Fin b→ℂ)) =
      (paperLiteralSupport1550 F).rank := by
  dsimp only
  let P := LinearMap.range (paperLiteralSupport1550 F).mulVecLin
  let A := (rawPairNormalConstraint x y i).mulVecLin
  let K := LinearMap.ker A
  let R := A.comp P.subtype
  have hRange : LinearMap.range R=
      LinearMap.range (rawPairNormalConstraint x y i*paperLiteralSupport1550 F).mulVecLin := by
    rw [Matrix.mulVecLin_mul,show R=A.comp P.subtype from rfl,LinearMap.range_comp,
      Submodule.range_subtype,LinearMap.range_comp]
  have hKer : LinearMap.ker R=(K⊓P).comap P.subtype := by
    ext u
    change A u.val=0 ↔ u.val∈K⊓P
    rw [Submodule.mem_inf,LinearMap.mem_ker]
    simp [u.property]
  have he := (Submodule.comapSubtypeEquivOfLe (inf_le_right : K⊓P≤P)).finrank_eq
  have hr := LinearMap.finrank_range_add_finrank_ker R
  rw [hRange,hKer,he] at hr
  exact hr

#print axioms paperLiteralGamma_permute1550
#print axioms paperLiteralSupport_permute1550
#print axioms paperLiteralRestriction_permute1550
#print axioms paperLiteralRestriction_dim1550
end
end RectangularH3.PaperPencil
