import SharedSpinePhysicalScalarBasis

namespace RectangularH3.SharedSpine
open TensorProduct LinearMap Module

variable {K I Y U J : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]

omit [Fintype J] [DecidableEq J] in
theorem scalar_physical_inclusion_injective :
    Function.Injective (scalarPhysicalCoreInclusion (I := I) (Y := Y) (J := J) (K := K)) := by
  intro x y h
  apply scalarPhysicalRows.injective
  funext i
  have H := congrArg (fun t => (scalarPhysicalRows t i).1) h
  simpa only [scalar_physical_inclusion_rows] using H

theorem scalar_physical_disjoint (owner : J → I) (lam : J → K)
    (mu : J → I → K) (v : J → I → Y) :
    Disjoint (LinearMap.ker (scalarPhysicalRead (I := I) (J := J) (Y := Y) (K := K)))
      (Submodule.span K (Set.range (scalarPhysicalRadial owner lam mu v))) := by
  classical
  let R := scalarPhysicalRadial owner lam mu v
  let D := scalarPhysicalRead (I := I) (J := J) (Y := Y) (K := K)
  let P : (I × J → K) →ₗ[K] ((Option I → K) ⊗[K] (Y × (J → K))) := Fintype.linearCombination K R
  rw [disjoint_iff_inf_le]
  intro x hx
  have hEq : Set.EqOn (P.comp D) (LinearMap.id : ((Option I → K) ⊗[K] (Y × (J → K))) →ₗ[K] _) (Set.range R) := by
    intro y hy
    obtain ⟨i,rfl⟩ := hy
    change P (D (R i)) = R i
    rw [show D (R i) = Pi.single i 1 from scalar_physical_radial_coordinate owner lam mu v i]
    simp [P,Fintype.linearCombination_apply_single]
  have hx0 := LinearMap.eqOn_span hEq hx.2
  change P (D x) = x at hx0
  have hD : D x = 0 := hx.1
  rw [hD,map_zero] at hx0
  rw [Submodule.mem_bot]
  exact hx0.symm

/-- The genuine core's given radial basis and the literal scalar radials
form one independent spanning roster for the physical quotient kernel. -/
theorem scalar_physical_roster {C : Type} (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U)
    (owner : J → I) (lam : J → K) (mu : J → I → K) (v : J → I → Y)
    (core : C → (Option I → K) ⊗[K] Y) (hc : LinearIndependent K core)
    (hspan : Submodule.span K (Set.range core) = ker (scalarTangentPreRaw F₀ F)) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
    let roster := Sum.elim (scalarPhysicalCoreInclusion (J := J) ∘ core)
      (scalarPhysicalRadial owner lam mu v)
    LinearIndependent K roster ∧
      Submodule.span K (Set.range roster) = ker (scalarTangentPreRaw Q₀ Q) := by
  classical
  dsimp only
  let inc := scalarPhysicalCoreInclusion (I := I) (Y := Y) (J := J) (K := K)
  let R := scalarPhysicalRadial owner lam mu v
  let D := scalarPhysicalRead (I := I) (J := J) (Y := Y) (K := K)
  have hImage : Submodule.span K (Set.range (inc ∘ core)) =
      (ker (scalarTangentPreRaw F₀ F)).map inc := by
    rw [Set.range_comp,Submodule.span_image,hspan]
  have hL : Submodule.span K (Set.range (inc ∘ core)) ≤ ker D := by
    rw [hImage]
    rintro _ ⟨t,_,rfl⟩
    change D (inc t) = 0
    funext ⟨l,j⟩
    rw [show D (inc t) (l,j) = (scalarPhysicalRows (inc t) (some l)).2 j from
      scalar_physical_read_row (inc t) l j]
    change (scalarPhysicalRows (scalarPhysicalCoreInclusion t) (some l)).2 j = 0
    rw [scalar_physical_inclusion_rows]
    rfl
  have hR : Disjoint (Submodule.span K (Set.range (inc ∘ core)))
      (Submodule.span K (Set.range R)) :=
    (scalar_physical_disjoint owner lam mu v).mono_left hL
  refine ⟨(hc.map' inc (LinearMap.ker_eq_bot.mpr scalar_physical_inclusion_injective)).sum_type
    (scalar_physical_radials_independent owner lam mu v) hR,?_⟩
  change Submodule.span K (Set.range (Sum.elim (inc ∘ core) R)) = _
  rw [Set.Sum.elim_range,Submodule.span_union,hImage]
  exact (scalar_physical_full_kernel F₀ F owner lam mu v).symm

#print axioms scalar_physical_roster
end RectangularH3.SharedSpine
