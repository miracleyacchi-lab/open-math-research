import SharedSpineFirstBatchPosition

namespace RectangularH3.SharedSpine
open Module LinearMap

/-- The same first-batch H columns, after the actual fixed-P shear,
still span the entire first pencil annihilator, not merely a list
satisfying its equations. -/
theorem firstBatch_changed_entire_pencil_frame
    {K Y D L : Type} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (E : Dual K Y ≃ₗ[K] Dual K Y) (C : Dual K Y →ₗ[K] Dual K D)
    (F : Y →ₗ[K] Y × D) (lam : K)
    (r : L → Dual K Y) (θ : L → Dual K D)
    (hOld : Submodule.span K (Set.range (fun j => (r j).coprod (θ j))) =
      (LinearMap.range (F - lam • LinearMap.inl K Y D)).dualAnnihilator) :
    Submodule.span K (Set.range (fun j => (E (r j)).coprod (θ j + C (r j)))) =
      (LinearMap.range (firstBatchChangedRow E C F - lam • LinearMap.inl K Y D)).dualAnnihilator := by
  classical
  let e := firstBatchPrimalChange E C
  let a := LinearEquiv.dualMap e
  have hrow (j : L) : a ((r j).coprod (θ j)) = (E (r j)).coprod (θ j + C (r j)) :=
    firstBatchPrimalChange_dual E C (r j) (θ j)
  have hm : Submodule.span K (Set.range (fun j => (E (r j)).coprod (θ j+C (r j)))) =
      (Submodule.span K (Set.range (fun j => (r j).coprod (θ j)))).map a.toLinearMap := by
    have hh : (fun j => (E (r j)).coprod (θ j+C (r j))) =
        a.toLinearMap ∘ (fun j => (r j).coprod (θ j)) := by
      funext j
      exact (hrow j).symm
    rw [hh,Set.range_comp,Submodule.span_image]
  rw [hm,hOld]
  ext φ
  obtain ⟨ψ,rfl⟩ := a.surjective φ
  have hIn (V : Y →ₗ[K] Y × D) (q : Dual K (Y × D)) :
      q ∈ (LinearMap.range V).dualAnnihilator ↔ ∀ y, q (V y) = 0 := by
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h y
      exact h _ ⟨y,rfl⟩
    · rintro h _ ⟨y,rfl⟩
      exact h y
  have hMap : a ψ ∈ ((LinearMap.range (F - lam • LinearMap.inl K Y D)).dualAnnihilator).map a.toLinearMap ↔
      ψ ∈ (LinearMap.range (F - lam • LinearMap.inl K Y D)).dualAnnihilator := by
    constructor
    · rintro ⟨v,hv,heq⟩
      have hv' : v = ψ := a.injective heq
      rwa [← hv']
    · intro h
      exact ⟨ψ,h,rfl⟩
  rw [hMap,hIn,hIn]
  obtain ⟨⟨u,v⟩,rfl⟩ := (Module.dualProdDualEquivDual K Y D).surjective ψ
  rw [Module.dualProdDualEquivDual_apply,show a (u.coprod v) = (E u).coprod (v+C u) from
    firstBatchPrimalChange_dual E C u v]
  change (∀ y, (u.coprod v) (F y - lam • (LinearMap.inl K Y D) y) = 0) ↔
    ∀ y, ((E u).coprod (v+C u)) ((firstBatchChangedRow E C F) y - lam • (LinearMap.inl K Y D) y) = 0
  exact (firstBatchChangedRow_pencil E C F lam u v).symm

#print axioms firstBatch_changed_entire_pencil_frame
end RectangularH3.SharedSpine
