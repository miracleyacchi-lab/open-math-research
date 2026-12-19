import CoreFanProductKernel196

/-! The shear basis vectors are literal decomposable scalar products;
the lifted product uses those same first factors and existing marks. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators

variable {K : Type*} [Field K] {U V Z : Type*} [DecidableEq U] [DecidableEq V]

theorem product_single196 (u : U) (l : V) :
    productVector196 (Pi.single u (1:K)) (Pi.single l 1) =
      Pi.single (u,l) 1 := by
  funext ⟨i,j⟩
  by_cases hi : i=u <;> by_cases hj : j=l <;>
    simp [productVector196,Prod.ext_iff,hi,hj,and_comm]

theorem product_shear196 (u v : U) (l : V) :
    productVector196 (Pi.single u (1:K)+Pi.single v 1) (Pi.single l 1) =
      (Pi.single (u,l) (1:K) : U × V → K)+Pi.single (v,l) 1 := by
  have hp := congrFun (product_single196 (K:=K) u l)
  have hq := congrFun (product_single196 (K:=K) v l)
  funext i
  change ((Pi.single u (1:K) : U → K) i.1+(Pi.single v (1:K) : U → K) i.1)*(Pi.single l (1:K) : V → K) i.2 =
    (Pi.single (u,l) (1:K) : U × V → K) i+(Pi.single (v,l) (1:K) : U × V → K) i
  rw [add_mul,←hp i,←hq i]
  rfl

variable {Q : Type*} [AddCommGroup Q] [Module K Q] [Fintype U]

theorem weightedCore_single196 (F : U → (Z → K) →ₗ[K] Q) (u : U) (v : Z → K) :
    (∑ i, (Pi.single u (1:K) : U → K) i • F i v) = F u v := by
  rw [Finset.sum_eq_single u]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem coreFan_genuine_shear_lift196 {h : ℕ}
    (L : (U × V → K) →ₗ[K] Q) (F : U → (Z → K) →ₗ[K] Q)
    (u w : U) (l : V) (v : Fin h → Z → K)
    (prescribed : L (Pi.single (u,l) 1+Pi.single (w,l) 1)=∑ i, (F u+F w) (v i)) :
    scalarCoreProduct196 (Pi.single u 1+Pi.single w 1) (Pi.single l 1) (-∑ i,v i) ∈
      LinearMap.ker (fullCoreMap196 L F) := by
  refine fullCoreMap_scalar_lift196 L F _ _ v ?_
  rw [product_shear196,prescribed]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,weightedCore_single196,LinearMap.add_apply]

theorem coreFan_genuine_spare_scalar_lift196 {h : ℕ}
    (L : (U × V → K) →ₗ[K] Q) (F : U → (Z → K) →ₗ[K] Q)
    (w : U) (l : V) (v : Fin h → Z → K)
    (prescribed : L (Pi.single (w,l) 1)=∑ i, F w (v i)) :
    scalarCoreProduct196 (Pi.single w 1) (Pi.single l 1) (-∑ i,v i) ∈
      LinearMap.ker (fullCoreMap196 L F) := by
  refine fullCoreMap_scalar_lift196 L F _ _ v ?_
  simp only [product_single196,prescribed,weightedCore_single196]

#print axioms coreFan_genuine_shear_lift196
#print axioms coreFan_genuine_spare_scalar_lift196
end RectangularH3.FortyEight.SmallWide
