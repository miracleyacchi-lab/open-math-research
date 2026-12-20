import SharedSpineFullMultibatchScalarNormal
import Mathlib.LinearAlgebra.Pi

namespace RectangularH3.SharedSpine
open LinearMap TensorProduct Module

variable {K I J Y U : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [AddCommGroup Y] [Module K Y]
    [AddCommGroup U] [Module K U]

/-- Literal FULL_MULTIBATCH §3 scalar radials, including each designated
mark as the owner branch. Each index (l,j) uses the original row l and scalar
coordinate j, not a separately chosen ambient point. -/
noncomputable def scalarPhysicalRadial (owner : J → I) (lam : J → K)
    (mu : J → I → K) (v : J → I → Y) (lj : I × J) :
    (Option I → K) ⊗[K] (Y × (J → K)) :=
  if lj.1=owner lj.2 then
    scalarMarkedFirst lj.1 (lam lj.2) ⊗ₜ[K] (0,Pi.single lj.2 1)
  else scalarMarkedFirst lj.1 (mu lj.2 lj.1) ⊗ₜ[K] (-v lj.2 lj.1,Pi.single lj.2 1)

noncomputable def scalarPhysicalRead {Y : Type} [AddCommGroup Y] [Module K Y] :
    ((Option I → K) ⊗[K] (Y × (J → K))) →ₗ[K] (I × J → K) :=
  LinearMap.pi fun ij => (LinearMap.proj ij.2).comp
    (scalarTangentPreRaw 0
      (fun l => if l=ij.1 then LinearMap.snd K Y (J → K) else 0))

omit [Fintype J] in
theorem scalar_physical_radial_coordinate (owner : J → I) (lam : J → K)
    (mu : J → I → K) (v : J → I → Y) (lj : I × J) :
    scalarPhysicalRead (scalarPhysicalRadial owner lam mu v lj) =
      (Pi.single lj 1 : I × J → K) := by
  classical
  rcases lj with ⟨l,j⟩
  funext ⟨p,i⟩
  unfold scalarPhysicalRadial
  by_cases h : l=owner j <;>
    simp only [h,if_true,if_false,scalarPhysicalRead,LinearMap.pi_apply,
      LinearMap.comp_apply,LinearMap.proj_apply,scalarTangentPreRaw_marked,
      LinearMap.zero_apply,smul_zero,sub_zero] <;>
    by_cases hl : l=p <;> by_cases hj : j=i <;>
    simp_all [Prod.ext_iff,eq_comm]

theorem scalar_physical_radials_independent (owner : J → I) (lam : J → K)
    (mu : J → I → K) (v : J → I → Y) :
    LinearIndependent K (scalarPhysicalRadial owner lam mu v) := by
  have h : scalarPhysicalRead ∘ scalarPhysicalRadial owner lam mu v =
      (Pi.basisFun K (I × J) : I × J → (I × J → K)) := by
    funext lj
    simpa only [Function.comp_apply,Pi.basisFun_apply] using
      scalar_physical_radial_coordinate owner lam mu v lj
  apply LinearIndependent.of_comp scalarPhysicalRead
  rw [h]
  exact (Pi.basisFun K (I × J)).linearIndependent

theorem scalar_physical_radial_in_kernel (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U)
    (owner : J → I) (lam : J → K) (mu : J → I → K) (v : J → I → Y) (lj : I × J) :
    let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
    let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
    scalarTangentPreRaw Q₀ Q (scalarPhysicalRadial owner lam mu v lj) = 0 := by
  classical
  rcases lj with ⟨l,j⟩
  dsimp only
  have hs (q : K) : q • (Pi.single j (1:K) : J → K) = Pi.single j q := by
    rw [← Pi.single_smul' j q (1:K),smul_eq_mul,mul_one]
  unfold scalarPhysicalRadial
  by_cases hj : l=owner j
  · rw [if_pos hj, scalarTangentPreRaw_marked, scalarRow_basis, scalarRow_basis]
    simp [scalarOwnedColumn,hj,hs]
  · rw [if_neg hj,scalarTangentPreRaw_marked]
    have hy : ((-v j l,Pi.single j 1) : Y × (J → K)) = (-v j l,0)+(0,Pi.single j 1) := by simp
    rw [hy,map_add,map_add,scalarRow_basis,scalarRow_basis,scalarRow_core,scalarRow_core]
    simp only [scalarOwnedColumn,if_neg hj]
    apply Prod.ext
    · change (F l (-v j l) + (F l (v j l) - mu j l • F₀ (v j l))) -
        mu j l • (F₀ (-v j l)+0) = 0
      rw [map_neg,map_neg,add_zero,smul_neg]
      abel
    · simp [hs]

#print axioms scalar_physical_radial_coordinate
#print axioms scalar_physical_radials_independent
#print axioms scalar_physical_radial_in_kernel
end RectangularH3.SharedSpine
