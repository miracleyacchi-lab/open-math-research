import CyclicTensorHead2320

namespace RectangularH3.G29OneTarget
open LinearMap
open scoped BigOperators TensorProduct

variable {a b c : ℕ}

def embedPhysicalRow2320 (g : Fin a) :
    (Fin b × Fin c → ℂ) →ₗ[ℂ] (TensorIndex a b c → ℂ) where
  toFun u p := if p.1 = g then u p.2 else 0
  map_add' u v := by
    funext p
    by_cases h : p.1 = g <;> simp [h]
  map_smul' t u := by
    funext p
    by_cases h : p.1 = g <;> simp [h]

def physicalRow2320 (g : Fin a) :
    (TensorIndex a b c → ℂ) →ₗ[ℂ] (Fin b × Fin c → ℂ) where
  toFun u p := u (g,p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def embedTensorRow2320 (g : Fin a) :
    ((Fin b → ℂ) ⊗[ℂ] (Fin c → ℂ)) →ₗ[ℂ] (TensorIndex a b c → ℂ) :=
  (embedPhysicalRow2320 g).comp (physicalPairCoordinates2320 b c).toLinearMap

noncomputable def rowDirection2320 (g : Fin a) (h : Fin a) : ℂ := if h = g then 1 else 0

theorem embed_tensor_row_pure2320 (g : Fin a) (y : Fin b → ℂ) (z : Fin c → ℂ) :
    embedTensorRow2320 g (y ⊗ₜ[ℂ] z) = pureCyclic2258 (rowDirection2320 g) y z := by
  funext p
  change (if p.1 = g then physicalPairCoordinates2320 b c (y ⊗ₜ[ℂ] z) p.2 else 0) =
    (if p.1 = g then (1 : ℂ) else 0) * y p.2.1 * z p.2.2
  rw [physical_pair_coordinates_tmul2320]
  by_cases h : p.1 = g <;> simp [h]

theorem sum_physical_rows2320 (u : TensorIndex a b c → ℂ) :
    (∑ g, embedPhysicalRow2320 g (physicalRow2320 g u)) = u := by
  funext p
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single p.1]
  · simp [embedPhysicalRow2320,physicalRow2320]
  · intro j _ h
    simp [embedPhysicalRow2320, Ne.symm h]
  · simp

section
variable {YQ ZQ : Fin a → Type*}
    [∀ i, AddCommGroup (YQ i)] [∀ i, Module ℂ (YQ i)]
    [∀ i, AddCommGroup (ZQ i)] [∀ i, Module ℂ (ZQ i)]

/-- Project every physical receiver row through its two original
quotients. No identification of different receiver charts is made. -/
noncomputable def nativeReceiverProject2320
    (P : ∀ g, (Fin b → ℂ) →ₗ[ℂ] YQ g) (Q : ∀ g, (Fin c → ℂ) →ₗ[ℂ] ZQ g) :
    (TensorIndex a b c → ℂ) →ₗ[ℂ] (∀ g, (YQ g ⊗[ℂ] ZQ g)) :=
  LinearMap.pi (fun g => (TensorProduct.map (P g) (Q g)).comp
    ((physicalPairCoordinates2320 b c).symm.toLinearMap.comp (physicalRow2320 g)))

theorem native_head_contains_all_receiver_kernel2320
    (P : ∀ g, (Fin b → ℂ) →ₗ[ℂ] YQ g) (Q : ∀ g, (Fin c → ℂ) →ₗ[ℂ] ZQ g)
    (hP : ∀ g, Function.Surjective (P g)) (hQ : ∀ g, Function.Surjective (Q g))
    (S : Submodule ℂ (TensorIndex a b c → ℂ))
    (hY : ∀ g y, y ∈ (P g).ker → ∀ z : Fin c → ℂ,
      pureCyclic2258 (rowDirection2320 g) y z ∈ S)
    (hZ : ∀ g z, z ∈ (Q g).ker → ∀ y : Fin b → ℂ,
      pureCyclic2258 (rowDirection2320 g) y z ∈ S) :
    (nativeReceiverProject2320 P Q).ker ≤ S := by
  intro T hT
  have h0 : nativeReceiverProject2320 P Q T = 0 := LinearMap.mem_ker.mp hT
  have hh (g : Fin a) : embedPhysicalRow2320 g (physicalRow2320 g T) ∈ S := by
    let C := physicalPairCoordinates2320 b c
    let Sg := S.comap (embedTensorRow2320 g)
    have hk := tensor_head_contains_exact_ker2320 (P g) (Q g) (hP g) (hQ g) Sg
      (fun y hy z => by
        change embedTensorRow2320 g (y ⊗ₜ[ℂ] z) ∈ S
        rw [embed_tensor_row_pure2320]
        exact hY g y hy z)
      (fun z hz y => by
        change embedTensorRow2320 g (y ⊗ₜ[ℂ] z) ∈ S
        rw [embed_tensor_row_pure2320]
        exact hZ g z hz y)
    have hv : C.symm (physicalRow2320 g T) ∈ (TensorProduct.map (P g) (Q g)).ker :=
      LinearMap.mem_ker.mpr (congrFun h0 g)
    have hp := hk hv
    change embedPhysicalRow2320 g (C (C.symm (physicalRow2320 g T))) ∈ S at hp
    rwa [LinearEquiv.apply_symm_apply] at hp
  rw [← sum_physical_rows2320 T]
  exact S.sum_mem (fun g _ => hh g)

theorem native_head_and_projected_surjectivity2320
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    (F : D →ₗ[ℂ] (TensorIndex a b c → ℂ))
    (P : ∀ g, (Fin b → ℂ) →ₗ[ℂ] YQ g) (Q : ∀ g, (Fin c → ℂ) →ₗ[ℂ] ZQ g)
    (hP : ∀ g, Function.Surjective (P g)) (hQ : ∀ g, Function.Surjective (Q g))
    (hY : ∀ g y, y ∈ (P g).ker → ∀ z : Fin c → ℂ,
      pureCyclic2258 (rowDirection2320 g) y z ∈ F.range)
    (hZ : ∀ g z, z ∈ (Q g).ker → ∀ y : Fin b → ℂ,
      pureCyclic2258 (rowDirection2320 g) y z ∈ F.range)
    (hProj : Function.Surjective ((nativeReceiverProject2320 P Q).comp F)) :
    Function.Surjective F :=
  surjective_of_projected_and_kernel F (nativeReceiverProject2320 P Q) hProj
    (fun T hT => native_head_contains_all_receiver_kernel2320 P Q hP hQ F.range hY hZ hT)

end
#print axioms embed_tensor_row_pure2320
#print axioms native_head_contains_all_receiver_kernel2320
#print axioms native_head_and_projected_surjectivity2320
end RectangularH3.G29OneTarget
