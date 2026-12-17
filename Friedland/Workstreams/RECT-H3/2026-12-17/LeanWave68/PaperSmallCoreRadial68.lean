import PaperSmallSlotSewn67
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
section
variable {Y V D : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]

theorem axisCoreMap_single68 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (i : Fin 6) (y : Y) : axisCoreMap67 A P S Δ (Pi.single i y)=coreRow67 A P S Δ i y := by
  rw [axisCoreMap_apply67,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

noncomputable def coreHeadRadial68 (y : Y) : Fin 6 → Y := Pi.single 1 y-Pi.single 0 y
noncomputable def coreTailRadial68 (i : Fin 4) (lam : ℂ) (y : Y) : Fin 6 → Y :=
  Pi.single i.succ.succ y-Pi.single 1 y-Pi.single 0 (lam • y)

theorem coreHeadRadial_pure68 (y : Y) :
    ∃ x : Fin 6 → ℂ, coreHeadRadial68 y = fun i => x i • y := by
  refine ⟨Pi.single 1 1-Pi.single 0 1,?_⟩
  funext i
  simp only [coreHeadRadial68,Pi.sub_apply,sub_smul,Pi.single_apply]
  split_ifs <;> simp

theorem coreTailRadial_pure68 (i : Fin 4) (lam : ℂ) (y : Y) :
    ∃ x : Fin 6 → ℂ, coreTailRadial68 i lam y = fun j => x j • y := by
  refine ⟨Pi.single i.succ.succ 1-Pi.single 1 1-Pi.single 0 lam,?_⟩
  funext j
  simp only [coreTailRadial68,Pi.sub_apply,sub_smul,Pi.single_apply]
  split_ifs <;> simp

theorem coreHeadRadial_kernel68 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (hA : ∀ y, P y=0 → A 0 y=A 1 y) (y : Y) (hy : P y=0) :
    coreHeadRadial68 y ∈ LinearMap.ker (axisCoreMap67 A P S Δ) := by
  rw [LinearMap.mem_ker,coreHeadRadial68,map_sub,axisCoreMap_single68,axisCoreMap_single68,
    coreRow_agree67 A P S Δ hA hy,sub_self]

theorem coreTailRadial_kernel68 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (i : Fin 4) (lam : ℂ) (y : Y)
    (hE : (A i.succ.succ+slotInc67 S Δ i.succ.succ) y-(A 1+slotInc67 S Δ 1) y =
      lam • (A 0+slotInc67 S Δ 0) y) :
    coreTailRadial68 i lam y ∈ LinearMap.ker (axisCoreMap67 A P S Δ) := by
  rw [LinearMap.mem_ker,coreTailRadial68,map_sub,map_sub,
    axisCoreMap_single68,axisCoreMap_single68,axisCoreMap_single68]
  apply Prod.ext
  · change (A i.succ.succ+slotInc67 S Δ i.succ.succ) y-(A 1+slotInc67 S Δ 1) y-
      (A 0+slotInc67 S Δ 0) (lam • y)=0
    rw [map_smul,hE,sub_self]
  · change P y-P y-0=0
    simp

theorem axisCoreMap_onto68 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (h0 : Function.Surjective (A 0+slotInc67 S Δ 0)) (hP : Function.Surjective P) :
    Function.Surjective (axisCoreMap67 A P S Δ) := by
  rintro ⟨z,q⟩
  obtain ⟨y,hy⟩ := hP q
  obtain ⟨x,hx⟩ := h0 (z-(A 1+slotInc67 S Δ 1) y)
  let u : Fin 6 → Y := Fin.cases x (Fin.cases y (fun _ : Fin 4 => 0))
  refine ⟨u,?_⟩
  rw [axisCoreMap_apply67,Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ (fun i : Fin 5 => coreRow67 A P S Δ i.succ (u i.succ))]
  simp only [u,Fin.cases_zero,Fin.cases_succ,map_zero,Finset.sum_const_zero,add_zero]
  change ((A 0+slotInc67 S Δ 0) x,(0 : D)) + ((A 1+slotInc67 S Δ 1) y,P y)=(z,q)
  rw [Prod.mk_add_mk,zero_add,hx,hy,sub_add_cancel]

end
#print axioms coreHeadRadial_pure68
#print axioms coreTailRadial_pure68
#print axioms coreHeadRadial_kernel68
#print axioms coreTailRadial_kernel68
#print axioms axisCoreMap_onto68
end RectangularH3.Paper.SmallSeam
