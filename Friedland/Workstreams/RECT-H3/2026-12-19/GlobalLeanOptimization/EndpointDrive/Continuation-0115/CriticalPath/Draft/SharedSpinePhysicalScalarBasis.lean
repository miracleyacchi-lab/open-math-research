import SharedSpinePhysicalScalarCore
import SharedSpinePhysicalScalarSplit

namespace RectangularH3.SharedSpine
open TensorProduct LinearMap Module
open scoped BigOperators

variable {K I Y U J : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]

/-- Core embeds by the genuine tensor map on the original marked factors. -/
noncomputable def scalarPhysicalCoreInclusion :
    ((Option I → K) ⊗[K] Y) →ₗ[K] ((Option I → K) ⊗[K] (Y × (J → K))) :=
  TensorProduct.map LinearMap.id (LinearMap.inl K Y (J → K))

omit [Fintype J] [DecidableEq J] in
theorem scalar_physical_inclusion_rows (x : (Option I → K) ⊗[K] Y) (l : Option I) :
    scalarPhysicalRows ((scalarPhysicalCoreInclusion (J := J)) x) l =
      (scalarPhysicalRows x l,0) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul u y => simp [scalarPhysicalCoreInclusion,scalar_physical_rows_tmul]
  | add x y hx hy => simp [hx,hy]

theorem scalar_physical_inclusion_quotient (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U)
    (C : J → I → U × (J → K)) (t : (Option I → K) ⊗[K] Y) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => C j l)
    scalarTangentPreRaw Q₀ Q ((scalarPhysicalCoreInclusion (J := J)) t)
      = (scalarTangentPreRaw F₀ F t,0) := by
  classical
  dsimp only
  rw [scalar_physical_row_sum,scalar_physical_row_sum]
  simp_rw [scalar_physical_inclusion_rows]
  rw [Fintype.sum_option,Fintype.sum_option]
  dsimp only [Option.elim]
  rw [scalarRow_core F₀ (fun j : J => (0, Pi.single j 1))]
  have H (i : I) := scalarRow_core (F i) (fun j => C j i) (scalarPhysicalRows t (some i))
  simp_rw [H]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_mk]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_mk, Finset.sum_const_zero, add_zero]

theorem scalar_physical_exact_core (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U)
    (C : J → I → U × (J → K)) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => C j l)
    let D := scalarPhysicalRead (I := I) (J := J) (Y := Y) (K := K)
    ker (scalarTangentPreRaw Q₀ Q) ⊓ ker D =
      (ker (scalarTangentPreRaw F₀ F)).map (scalarPhysicalCoreInclusion (J := J)) := by
  classical
  dsimp only
  ext x
  constructor
  · rintro ⟨hx,hr⟩
    have hzero := scalar_physical_core_recovery F₀ F C x ⟨hx,hr⟩
    let t : (Option I → K) ⊗[K] Y :=
      scalarPhysicalRows.symm (fun l => (scalarPhysicalRows x l).1)
    have ht : scalarPhysicalCoreInclusion (J := J) t = x := by
      apply scalarPhysicalRows.injective
      funext l
      rw [scalar_physical_inclusion_rows]
      have htrow : scalarPhysicalRows t l = (scalarPhysicalRows x l).1 :=
        congrFun (scalarPhysicalRows.apply_symm_apply _) l
      exact Prod.ext htrow (hzero l).symm
    refine ⟨t,?_,ht⟩
    have H := scalar_physical_inclusion_quotient F₀ F C t
    dsimp only at H
    rw [ht] at H
    have hx0 : scalarTangentPreRaw
        (scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J→K))))
        (fun l => scalarRow (F l) (fun j => C j l)) x = 0 := hx
    rw [hx0] at H
    exact (congrArg Prod.fst H).symm
  · rintro ⟨t,ht,rfl⟩
    refine ⟨?_,?_⟩
    · change scalarTangentPreRaw _ _ ((scalarPhysicalCoreInclusion (J := J)) t) = 0
      rw [scalar_physical_inclusion_quotient F₀ F C]
      change scalarTangentPreRaw F₀ F t = 0 at ht
      rw [ht]
      rfl
    · change scalarPhysicalRead ((scalarPhysicalCoreInclusion (J := J)) t) = 0
      funext ⟨l,j⟩
      rw [scalar_physical_read_row,scalar_physical_inclusion_rows]
      rfl

/-- FULL_MULTIBATCH §3: on the same original quotient, the kernel is
exactly the old core kernel plus the literal marked and ordinary radials. -/
theorem scalar_physical_full_kernel (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U)
    (owner : J → I) (lam : J → K) (mu : J → I → K) (v : J → I → Y) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
    ker (scalarTangentPreRaw Q₀ Q) =
      (ker (scalarTangentPreRaw F₀ F)).map (scalarPhysicalCoreInclusion (J := J)) ⊔
      Submodule.span K (Set.range (scalarPhysicalRadial owner lam mu v)) := by
  exact (scalar_physical_kernel_split F₀ F owner lam mu v).trans
    (congrArg (fun t => t ⊔ _) (scalar_physical_exact_core F₀ F
      (fun j l => scalarOwnedColumn F₀ F owner lam mu v j l)))

#print axioms scalar_physical_full_kernel
end RectangularH3.SharedSpine
