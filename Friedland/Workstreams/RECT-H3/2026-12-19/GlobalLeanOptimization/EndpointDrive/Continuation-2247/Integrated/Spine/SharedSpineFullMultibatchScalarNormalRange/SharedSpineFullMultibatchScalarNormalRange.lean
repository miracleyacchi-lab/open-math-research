import SharedSpineFullMultibatchScalarNormal
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
variable {K Y U J I : Type} [Field K] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
theorem scalar_full_prescribed_normal_space
    (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U) (owner : J → I)
    (lam : J → K) (mu : J → I → K) (v : J → I → Y)
    (i : J) (hsep : ∀ j, owner j = owner i → j ≠ i → lam j ≠ lam i)
    (hmu : ∀ j, owner j ≠ owner i → mu j (owner i) ≠ lam i)
    (N : Submodule K (Dual K U)) (lift : N →ₗ[K] Dual K (J → K))
    (hCore : ∀ r : Dual K U, r ∈ N ↔
      (∀ x, r (F (owner i) x - lam i • F₀ x) = 0) ∧
      ∀ l, l ≠ owner i → r (F l (v i l) - mu i l • F₀ (v i l)) = 0)
    (hLift : ∀ (r : N) (j : J), (lift r) (Pi.single j 1) =
      if owner j = owner i then 0 else r.val (F₀ (v j (owner i)))) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
    let x := scalarMarkedFirst (owner i) (lam i)
    let y : Y × (J → K) := (0, Pi.single i 1)
    (Submodule.span K (Set.range (fun vw : (Option I → K) × (Y × (J → K)) =>
      scalarTangentPreRaw Q₀ Q ((vw.1 ⊗ₜ[K] y) + (x ⊗ₜ[K] vw.2))))).dualAnnihilator =
      LinearMap.range ((Module.dualProdDualEquivDual K U (J → K)).toLinearMap.comp (N.subtype.prod lift)) := by
  dsimp only
  let e := Module.dualProdDualEquivDual K U (J → K)
  ext φ
  obtain ⟨⟨r,s⟩,rfl⟩ := e.surjective φ
  let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
  let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
  let x := scalarMarkedFirst (owner i) (lam i)
  let y : Y × (J → K) := (0, Pi.single i 1)
  let f := fun vw : (Option I → K) × (Y × (J → K)) =>
      scalarTangentPreRaw Q₀ Q ((vw.1 ⊗ₜ[K] y) + (x ⊗ₜ[K] vw.2))
  change e (r,s) ∈ (Submodule.span K (Set.range f)).dualAnnihilator ↔
    e (r,s) ∈ LinearMap.range (e.toLinearMap.comp (N.subtype.prod lift))
  have he : e (r,s) = r.coprod s := Module.dualProdDualEquivDual_apply K U (J → K) r s
  have ha : e (r,s) ∈ (Submodule.span K (Set.range f)).dualAnnihilator ↔
      ∀ u w, (r.coprod s) (f (u,w)) = 0 := by
    rw [he,Submodule.mem_dualAnnihilator]
    constructor
    · intro h u w
      exact h _ (Submodule.subset_span ⟨(u,w),rfl⟩)
    · intro h z hz
      have hl : Submodule.span K (Set.range f) ≤ ker (r.coprod s) := by
        apply Submodule.span_le.mpr
        rintro - ⟨⟨u,w⟩,rfl⟩
        exact mem_ker.mpr (h u w)
      exact mem_ker.mp (hl hz)
  rw [ha]
  have hgraph := scalar_full_prescribed_normal_graph F₀ F owner lam mu v i hsep hmu N lift hCore hLift r s
  dsimp only at hgraph
  change _ ↔ _
  rw [show (∀ u w, (r.coprod s) (f (u,w)) = 0) ↔
    (r,s) ∈ range (N.subtype.prod lift) from hgraph]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,by change e ((N.subtype.prod lift) z) = _; rw [hz]⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,e.injective hz⟩
#print axioms scalar_full_prescribed_normal_space
end RectangularH3.SharedSpine
