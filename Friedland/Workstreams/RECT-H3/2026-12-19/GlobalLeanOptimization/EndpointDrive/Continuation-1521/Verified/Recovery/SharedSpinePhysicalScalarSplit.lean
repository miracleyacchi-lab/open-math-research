import SharedSpinePhysicalScalarRadials

namespace RectangularH3.SharedSpine
open LinearMap TensorProduct Module
open scoped BigOperators

variable {K I J Y U : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [AddCommGroup Y] [Module K Y]
    [AddCommGroup U] [Module K U]

/-- No chosen quotient coordinates beyond the original row maps.
The literal scalar radials remove all nonzero first-row scalar slots;
the remaining kernel is exactly the part annihilated by their readback. -/
theorem scalar_physical_kernel_split (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U)
    (owner : J → I) (lam : J → K) (mu : J → I → K) (v : J → I → Y) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
    let P := scalarTangentPreRaw Q₀ Q
    let R := scalarPhysicalRadial owner lam mu v
    let D := scalarPhysicalRead (I := I) (J := J) (Y := Y) (K := K)
    ker P = (ker P ⊓ ker D) ⊔ Submodule.span K (Set.range R) := by
  classical
  dsimp only
  let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
  let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
  let P := scalarTangentPreRaw Q₀ Q
  let R := scalarPhysicalRadial owner lam mu v
  let D := scalarPhysicalRead (I := I) (J := J) (Y := Y) (K := K)
  let T := Submodule.span K (Set.range R)
  change ker P = (ker P ⊓ ker D) ⊔ T
  have hT : T ≤ ker P := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact scalar_physical_radial_in_kernel F₀ F owner lam mu v i)
  apply le_antisymm ?_ (sup_le inf_le_left hT)
  intro x hx
  let u := ∑ i, D x i • R i
  have hu : u ∈ T := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hDu : D u = D x := by
    change D (∑ i, D x i • R i) = D x
    simp only [map_sum,map_smul]
    simp_rw [show ∀ i, D (R i) = Pi.single i 1 from
      scalar_physical_radial_coordinate owner lam mu v]
    simpa only [Pi.basisFun_apply,Pi.basisFun_repr] using
      (Pi.basisFun K (I × J)).sum_repr (D x)
  have hx₀ : x-u ∈ ker P ⊓ ker D := by
    refine ⟨Submodule.sub_mem _ hx (hT hu),?_⟩
    change D (x-u) = 0
    rw [map_sub,hDu,sub_self]
  exact Submodule.mem_sup.mpr ⟨x-u,hx₀,u,hu,sub_add_cancel _ _⟩

#print axioms scalar_physical_kernel_split
end RectangularH3.SharedSpine
