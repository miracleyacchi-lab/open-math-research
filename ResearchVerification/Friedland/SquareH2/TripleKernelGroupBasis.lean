import ResearchVerification.Friedland.SquareH2.TripleKernelGroupKernel

namespace ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleMinrankOpen
open scoped BigOperators Classical

variable {m d E : ℕ}

noncomputable def basis (s t : Fin m → ℂ) (u : Param m d E → ℂ) :=
  Module.finBasis ℂ (Ker s t u)

noncomputable def coeff (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    ProjectiveLinearRadial.Coeff (Fin (Module.finrank ℂ (Ker s t u))) (Fin m) (Fin m) 3 :=
  fun k l i j => (basis s t u k).val (l,i,j)

theorem value_basis (s t : Fin m → ℂ) (u : Param m d E → ℂ) (F : Ker s t u) :
    ProjectiveLinearRadial.value (coeff s t u) ((basis s t u).equivFun F)=
      fun l i j => F.val (l,i,j) := by
  classical
  let b := basis s t u
  have H := b.sum_equivFun F
  funext l i j
  have h := congrArg (fun X : Ker s t u => X.val (l,i,j)) H
  simpa only [ProjectiveLinearRadial.value,coeff,b,Submodule.coe_sum,
    Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

noncomputable def dirs : TripleGroupedDetector.Directions :=
  fun i j => if i=j then 1 else 0

theorem dirs_injective (a : Fin 3 → ℂ) (ha : a≠0) :
    (fun l => ∑ k,a k*dirs k l)≠0 := by
  have H : (fun l => ∑ k,a k*dirs k l)=a := by
    funext l
    simp [dirs,mul_ite]
  rwa [H]

#print axioms value_basis
#print axioms dirs_injective

end ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly
