import CoreFanHigherPhysicalWitness411
import CoreFanHigherAmbientAdapter412
import CoreFanReindex262

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

abbrev HigherLiteralMarks416 (J U V : Type) := (J × U) ⊕ (J × V)

def higherLiteralProductPoly416 {J U V Q : Type} (e : J ⊕ Q ≃ U × V) :
    Matrix (J ⊕ Q) J (MvPolynomial (HigherLiteralMarks416 J U V) ℂ) :=
  fun i j => X (.inl (j,(e i).1)) * X (.inr (j,(e i).2))

theorem higherLiteralAmbient416 {J U V Q : Type} [Fintype J] [Fintype U] [Fintype V]
    [Fintype Q] [DecidableEq J] [DecidableEq U] [DecidableEq V] [DecidableEq Q]
    (e : J ⊕ Q ≃ U × V) (A : (U × V→ℂ) →ₗ[ℂ] (Q→ℂ))
    (x : J → U → ℂ) (y : J → V → ℂ)
    (hi : LinearIndependent ℂ (fun j => productVector196 (x j) (y j)))
    (hk : ∀ j, A (productVector196 (x j) (y j))=0) (hs : Function.Surjective A) :
    let B := higherLiteralProductPoly416 e
    let w : HigherLiteralMarks416 J U V → ℂ := Sum.elim (fun ij => x ij.1 ij.2) (fun ij => y ij.1 ij.2)
    let M := (LinearMap.toMatrix' A).submatrix (Equiv.refl Q) e
    ∃ u : HigherAmbientVar412 (HigherLiteralMarks416 J U V) J Q → ℂ, u ∘ Sum.inl=w ∧
      ((higherAmbientPoly412 B).map (eval u)).det≠0 ∧
      fanQuotientTail348 ((higherAmbientPoly412 B).map (eval u))⁻¹=M := by
  let B := higherLiteralProductPoly416 e
  let w : HigherLiteralMarks416 J U V → ℂ := Sum.elim (fun ij => x ij.1 ij.2) (fun ij => y ij.1 ij.2)
  let M := (LinearMap.toMatrix' A).submatrix (Equiv.refl Q) e
  let k : (U × V→ℂ) ≃ₗ[ℂ] (J ⊕ Q→ℂ) :=
    { toFun := fun t => t ∘ e
      invFun := fun t => t ∘ e.symm
      left_inv := fun t => funext fun j => by simp [Function.comp_def]
      right_inv := fun t => funext fun j => by simp [Function.comp_def]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hB : (B.map (eval w))ᵀ = fun j => k (productVector196 (x j) (y j)) := by
    apply Matrix.ext
    intro j i
    simp [B,w,k,higherLiteralProductPoly416, productVector196, Matrix.map_apply]
  have hBi : Function.Injective (B.map (eval w)).mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    change LinearIndependent ℂ (B.map (eval w))ᵀ
    rw [hB]
    exact hi.map' k.toLinearMap (LinearMap.ker_eq_bot.mpr k.injective)
  have hM (v : U × V→ℂ) : M.mulVec (k v) = A v := by
    change (((LinearMap.toMatrix' A).submatrix (Equiv.refl Q) e).mulVec (v ∘ e)) = _
    rw [Matrix.submatrix_mulVec_equiv]
    have he : (v ∘ e) ∘ e.symm=v := by funext i; simp [Function.comp_def]
    rw [he]
    exact DFunLike.congr_fun (Matrix.toLin'_toMatrix' A) v
  have hMs : Function.Surjective M.mulVec := by
    intro v
    obtain ⟨z,hz⟩ := hs v
    exact ⟨k z,(hM z).trans hz⟩
  have hzero : M * B.map (eval w)=0 := by
    apply Matrix.ext
    intro i j
    have hcol : (B.map (eval w)).mulVec (Pi.single j 1) = k (productVector196 (x j) (y j)) := by
      rw [Matrix.mulVec_single_one]
      exact congrFun hB j
    have hh := congrFun (hM (productVector196 (x j) (y j))) i
    rw [←hcol,Matrix.mulVec_mulVec,Matrix.mulVec_single_one,hk] at hh
    exact hh
  exact higherAmbient_readback412 B w M hBi hzero hMs

#print axioms higherLiteralAmbient416
end
end RectangularH3.FortyEight.SmallWide
