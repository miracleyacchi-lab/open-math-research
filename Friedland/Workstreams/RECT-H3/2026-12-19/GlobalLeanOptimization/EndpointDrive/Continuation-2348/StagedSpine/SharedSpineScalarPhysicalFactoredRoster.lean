import SharedSpinePhysicalRadialRoster

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct

variable {K Y U I J C : Type} [Field K] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Same core and scalar rows give a surjective physical quotient map:
the old core image is included unchanged and the zero first row covers
the new scalar coordinates. -/
theorem scalar_physical_full_surjective
    (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U)
    (owner : J → I) (lam : J → K) (mu : J → I → K) (v : J → I → Y)
    (hCore : Function.Surjective (scalarTangentPreRaw F₀ F)) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
    Function.Surjective (scalarTangentPreRaw Q₀ Q) := by
  classical
  let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
  let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
  dsimp only
  rintro ⟨y,s⟩
  obtain ⟨t,ht⟩ := hCore y
  have hScalar : Q₀ (0,s) = (0,s) := by
    change (F₀ 0,0) + ∑ j, s j • ((0,Pi.single j 1) : U × (J → K)) = (0,s)
    apply Prod.ext
    · simp [Prod.fst_add,Prod.fst_sum]
    · simp only [Prod.snd_add,Prod.snd_sum,zero_add]
      change (∑ j, s j • (Pi.single j (1 : K) : J → K)) = s
      simpa only [Pi.basisFun_apply,Pi.basisFun_repr] using (Pi.basisFun K J).sum_repr s
  refine ⟨scalarPhysicalCoreInclusion t + ((Pi.single (none : Option I) 1) ⊗ₜ[K] (0,s)),?_⟩
  change scalarTangentPreRaw Q₀ Q _ = (y,s)
  rw [map_add,scalar_physical_inclusion_quotient,ht]
  have h0 : scalarTangentPreRaw Q₀ Q ((Pi.single (none : Option I) 1) ⊗ₜ[K] (0,s)) = Q₀ (0,s) := by
    simp [scalarTangentPreRaw,Fintype.linearCombination_apply_single]
  rw [h0,hScalar]
  exact Prod.ext (add_zero _) (zero_add _)

/-- A literal factored physical roster with the first/second designated
products present as actual labels of that same spanning kernel. -/
theorem scalar_physical_factored_full_roster
    (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U)
    (owner : J → I) (lam : J → K) (mu : J → I → K) (v : J → I → Y)
    (xc : C → (Option I → K)) (yc : C → Y)
    (hc : LinearIndependent K (fun i => xc i ⊗ₜ[K] yc i))
    (hspan : Submodule.span K (Set.range (fun i => xc i ⊗ₜ[K] yc i)) =
      LinearMap.ker (scalarTangentPreRaw F₀ F)) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
    ∃ (x : C ⊕ (I × J) → (Option I → K))
      (y : C ⊕ (I × J) → Y × (J → K)),
      LinearIndependent K (fun l => x l ⊗ₜ[K] y l) ∧
      Submodule.span K (Set.range (fun l => x l ⊗ₜ[K] y l)) = LinearMap.ker (scalarTangentPreRaw Q₀ Q) ∧
      ∀ j, x (.inr (owner j,j)) = scalarMarkedFirst (owner j) (lam j) ∧
        y (.inr (owner j,j)) = (0,Pi.single j 1) := by
  classical
  let x : C ⊕ (I × J) → (Option I → K) := Sum.elim xc fun lj =>
    scalarMarkedFirst lj.1 (if lj.1 = owner lj.2 then lam lj.2 else mu lj.2 lj.1)
  let y : C ⊕ (I × J) → Y × (J → K) := Sum.elim (fun c => (yc c,0)) fun lj =>
    (if lj.1 = owner lj.2 then 0 else -v lj.2 lj.1,Pi.single lj.2 1)
  have hE : (fun l => x l ⊗ₜ[K] y l) =
      Sum.elim (scalarPhysicalCoreInclusion (J := J) ∘ fun i => xc i ⊗ₜ[K] yc i)
        (scalarPhysicalRadial owner lam mu v) := by
    funext l
    rcases l with l | l
    · simp [x,y,scalarPhysicalCoreInclusion]
    · by_cases h : l.1 = owner l.2 <;> simp [x,y,scalarPhysicalRadial,h]
  obtain ⟨hi,hs⟩ := scalar_physical_roster F₀ F owner lam mu v
    (fun i => xc i ⊗ₜ[K] yc i) hc hspan
  refine ⟨x,y,hE.symm ▸ hi,hE.symm ▸ hs,?_⟩
  intro j
  simp [x,y]

#print axioms scalar_physical_full_surjective
#print axioms scalar_physical_factored_full_roster
end RectangularH3.SharedSpine
