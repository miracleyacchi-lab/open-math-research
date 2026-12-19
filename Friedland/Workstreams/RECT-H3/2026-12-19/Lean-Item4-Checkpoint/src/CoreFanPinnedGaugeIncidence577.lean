import CoreFanPinnedQuotientIncidence575

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

def pinnedHigherCellValue577 {p s k d E : ℕ} (mark : Fin k ↪ Fin p)
    (A : Matrix (Fin E) (HigherFirst432 p s × HigherSecond432 k d) ℂ)
    (B : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℂ) :
    PhysicalMixedCell387 mark s (d+1) → Fin E → ℂ
  | .inl i => A.col (higherOwnedCell574 mark (.inl i))
  | .inr (i,j) => ∑ l, B i l j • A.col (.inl (mark i),.inr l)

/-- The whole private basis adjustment stays inside the same owned pair
tangent. The exact physical covector kills all adjusted columns too. -/
theorem pinned_higher_gauge_incidence577 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (t : HigherGramExtra565 J c r → ℂ)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (hz : HigherPinned571 mark sel z)
    (B : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
    (ℓ : Fin k → Module.Dual ℂ (Fin E → ℂ)) :
    let x := higherGramExtension565 e₁ e₂ t z
    let m := literalMarkOf294 (x ∘ Sum.inl)
    let β := e.trans (e₁.prodCongr e₂).symm
    let A := (higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)
    let C : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin E → ℂ) :=
      ⟨⟨fun u => u ∘ β,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    let M := fanQuotientTail348 A⁻¹
    (∀ i, (ℓ i).comp (M.mulVecLin.comp C) ∈
      (range (literalPairMatrix362 m (sel i)).mulVecLin).dualAnnihilator) →
    ∀ cell : PhysicalMixedCell387 mark s (d+1),
      ℓ (higherCellOwner574 cell) (pinnedHigherCellValue577 mark (M.submatrix _root_.id e.symm) B cell)=0 := by
  classical
  dsimp only
  intro hℓ cell
  let M := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹
  have hZero (cell : PhysicalMixedCell387 mark s (d+1)) :
      ℓ (higherCellOwner574 cell)
        ((M.submatrix _root_.id e.symm).col (higherOwnedCell574 mark cell))=0 :=
    pinned_quotient_incidence575 e₁ e₂ e mark sel t z hz cell _ (hℓ _)
  rcases cell with i | ⟨i,j⟩
  · exact hZero (.inl i)
  · change ℓ i (∑ l, B i l j • (M.submatrix _root_.id e.symm).col (.inl (mark i),.inr l))=0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun l _ => by
      rw [map_smul,show ℓ i ((M.submatrix _root_.id e.symm).col (.inl (mark i),.inr l))=0 from
          hZero (.inr (i,l)),smul_zero])

#print axioms pinned_higher_gauge_incidence577
end
end RectangularH3.FortyEight.SmallWide
