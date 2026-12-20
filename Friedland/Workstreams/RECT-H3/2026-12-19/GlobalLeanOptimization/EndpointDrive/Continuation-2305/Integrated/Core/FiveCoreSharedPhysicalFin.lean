import FiveCoreSharedPhysicalExact
import FiveCoreOriginalPhysicalBlocks

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

private theorem range_kernel_reindex
    {I J K I' J' K' : Type*}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (A : Matrix J I ℂ) (P : Matrix K J ℂ)
    (ei : I' ≃ I) (ej : J' ≃ J) (ek : K' ≃ K)
    (hA : Function.Injective A.mulVec) (hP : Function.Surjective P.mulVec)
    (h : LinearMap.range A.mulVecLin = LinearMap.ker P.mulVecLin) :
    Function.Injective (A.submatrix ej ei).mulVec ∧
      Function.Surjective (P.submatrix ek ej).mulVec ∧
      LinearMap.range (A.submatrix ej ei).mulVecLin =
        LinearMap.ker (P.submatrix ek ej).mulVecLin := by
  let A' := A.submatrix ej ei
  let P' := P.submatrix ek ej
  have ha (u : I' → ℂ) : A' *ᵥ u = (A *ᵥ (u ∘ ei.symm)) ∘ ej :=
    Matrix.submatrix_mulVec_equiv A u ej ei
  have hp (v : J' → ℂ) : P' *ᵥ v = (P *ᵥ (v ∘ ej.symm)) ∘ ek :=
    Matrix.submatrix_mulVec_equiv P v ek ej
  refine ⟨?_,?_,?_⟩
  · intro u v H
    change A' *ᵥ u = A' *ᵥ v at H
    rw [ha,ha] at H
    have H₁ := hA (funext fun j => by simpa using congrFun H (ej.symm j))
    funext i
    simpa using congrFun H₁ (ei i)
  · intro v
    obtain ⟨u,H⟩ := hP (v ∘ ek.symm)
    refine ⟨u ∘ ej,?_⟩
    change P' *ᵥ (u ∘ ej) = v
    rw [hp]
    have hu : (u ∘ ej) ∘ ej.symm = u := by funext j; simp
    rw [hu,H]
    funext k
    simp
  · apply le_antisymm
    · rintro v ⟨u,rfl⟩
      refine LinearMap.mem_ker.mpr ?_
      change P' *ᵥ (A' *ᵥ u) = 0
      rw [hp,ha]
      have hu : ((A *ᵥ (u ∘ ei.symm)) ∘ ej) ∘ ej.symm = A *ᵥ (u ∘ ei.symm) := by
        funext j
        simp
      rw [hu]
      have H₁ : A *ᵥ (u ∘ ei.symm) ∈ LinearMap.ker P.mulVecLin := by
        rw [← h]
        exact ⟨_,rfl⟩
      have H₂ := LinearMap.mem_ker.mp H₁
      change P *ᵥ (A *ᵥ (u ∘ ei.symm)) = 0 at H₂
      rw [H₂]
      rfl
    · intro v hv
      have H₁ : v ∘ ej.symm ∈ LinearMap.range A.mulVecLin := by
        rw [h]
        refine LinearMap.mem_ker.mpr ?_
        have H₂ := LinearMap.mem_ker.mp hv
        change P' *ᵥ v = 0 at H₂
        rw [hp] at H₂
        funext k
        simpa using congrFun H₂ (ek.symm k)
      obtain ⟨u,Hu⟩ := H₁
      refine ⟨u ∘ ei,?_⟩
      change A' *ᵥ (u ∘ ei) = v
      rw [ha]
      have hu : (u ∘ ei) ∘ ei.symm = u := by funext j; simp
      change A *ᵥ u = v ∘ ej.symm at Hu
      rw [hu,Hu]
      funext j
      simp

/-- The exact original finite coordinate order accepted by the cotangent
criterion, not only a sigma-labelled surrogate. -/
theorem physical_original_chart_exact
    {G : Type*} [Fintype G] [DecidableEq G]
    {a b H R : ℕ} {n r h : G → ℕ}
    (x : ∀ g, Fin (r g) → Fin a → ℂ)
    (y : ∀ g, Fin (r g) → Fin (n g) → ℂ)
    (e : ∀ g, Fin (r g) ⊕ Fin (h g) ≃ Fin a × Fin (n g))
    (eB : Fin b ≃ Σ s, Fin (n s)) (eH : Fin H ≃ Σ s, Fin (h s))
    (eR : Fin R ≃ Σ s, Fin (r s))
    (hd : ∀ g, (physicalPivotBlock (x g) (y g) (e g)).det ≠ 0) :
    let X := fun v : Fin R => x (eR v).1 (eR v).2
    let Y := fun v : Fin R => groupVector (eR v).1 (y (eR v).1 (eR v).2) ∘ eB
    let F := fun g => physicalBlockChart (x g) (y g) (e g)
    let P := (physicalBlockQuotient F).submatrix eH ((Equiv.refl (Fin a)).prodCongr eB)
    Function.Injective (radialColumns X Y).mulVecLin ∧
      Function.Surjective P.mulVecLin ∧
      LinearMap.range (radialColumns X Y).mulVecLin = LinearMap.ker P.mulVecLin := by
  obtain ⟨hA,hP,h⟩ := physical_shared_chart_exact x y e hd
  exact range_kernel_reindex (physicalRadials x y) _ eR ((Equiv.refl (Fin a)).prodCongr eB) eH hA hP h

#print axioms physical_original_chart_exact
end RectangularH3.FiveCorePoles.Cotangent
