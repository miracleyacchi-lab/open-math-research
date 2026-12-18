import CoreFanReserveLift192
import Mathlib.Data.Fintype.Sum

/-! Literal full-space product coordinates for the zero-height scalar
reserve. These lemmas glue the two linear restrictions before claiming
that any record vector lies in the actual kernel. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators

variable {K U V Z Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]

def productVector196 (x : U → K) (y : V → K) : U × V → K :=
  fun q => x q.1*y q.2

def scalarCoreProduct196 (x : U → K) (y : V → K) (v : Z → K) :
    U × (V ⊕ Z) → K :=
  productVector196 x (Sum.elim y v)

def coordinateRestrict196 {D E : Type*} (f : D → E) :
    (E → K) →ₗ[K] (D → K) where
  toFun w z := w (f z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coreBlockMap196 [Fintype U] (F : U → (Z → K) →ₗ[K] Q) :
    (U × Z → K) →ₗ[K] Q :=
  ∑ i, (F i).comp (coordinateRestrict196 (fun z => (i,z)))

theorem coreBlockMap_product196 [Fintype U] (F : U → (Z → K) →ₗ[K] Q)
    (x : U → K) (v : Z → K) :
    coreBlockMap196 F (productVector196 x v) = ∑ i, x i • F i v := by
  rw [coreBlockMap196,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul (F i) (x i) v

def fullCoreMap196 [Fintype U] (L : (U × V → K) →ₗ[K] Q)
    (F : U → (Z → K) →ₗ[K] Q) : (U × (V ⊕ Z) → K) →ₗ[K] Q :=
  L.comp (coordinateRestrict196 (fun q : U × V => (q.1,.inl q.2))) +
    (coreBlockMap196 F).comp (coordinateRestrict196 (fun q : U × Z => (q.1,.inr q.2)))

theorem fullCoreMap_apply196 [Fintype U] (L : (U × V → K) →ₗ[K] Q)
    (F : U → (Z → K) →ₗ[K] Q) (x : U → K) (y : V → K) (v : Z → K) :
    fullCoreMap196 L F (scalarCoreProduct196 x y v) =
      L (productVector196 x y)+∑ i, x i • (F i) v := by
  change L (productVector196 x y)+coreBlockMap196 F (productVector196 x v)=_
  rw [coreBlockMap_product196]

theorem fullCoreMap_fixed_mark196 [Fintype U] (L : (U × V → K) →ₗ[K] Q)
    (F : U → (Z → K) →ₗ[K] Q) (x : U → K) (y : V → K)
    (mark : L (productVector196 x y)=0) :
    scalarCoreProduct196 x y (0 : Z → K) ∈ LinearMap.ker (fullCoreMap196 L F) := by
  change fullCoreMap196 L F (scalarCoreProduct196 x y (0 : Z → K))=0
  rw [fullCoreMap_apply196,mark]
  simp

theorem fullCoreMap_scalar_lift196 [Fintype U] {h : ℕ}
    (L : (U × V → K) →ₗ[K] Q)
    (F : U → (Z → K) →ₗ[K] Q) (x : U → K) (y : V → K) (v : Fin h → Z → K)
    (hv : L (productVector196 x y) = ∑ i, ∑ j, x j • F j (v i)) :
    scalarCoreProduct196 x y (-∑ i,v i) ∈ LinearMap.ker (fullCoreMap196 L F) := by
  change fullCoreMap196 L F (scalarCoreProduct196 x y (-∑ i,v i))=0
  rw [fullCoreMap_apply196,hv]
  simp only [map_neg,map_sum,smul_neg,Finset.sum_neg_distrib,Finset.smul_sum]
  rw [Finset.sum_comm,add_neg_cancel]

theorem fullCoreMap_spare_product196 [Fintype U] [DecidableEq U]
    (L : (U × V → K) →ₗ[K] Q)
    (F : U → (Z → K) →ₗ[K] Q) (i j : U) (l : K) (v : Z → K)
    (hv : F j v=l • F i v) :
    scalarCoreProduct196 (Pi.single j 1-l • Pi.single i 1) (0 : V → K) v ∈
      LinearMap.ker (fullCoreMap196 L F) := by
  classical
  change fullCoreMap196 L F (scalarCoreProduct196 (Pi.single j 1-l • Pi.single i 1) (0 : V → K) v)=0
  rw [fullCoreMap_apply196]
  have hz : productVector196 (Pi.single j 1-l • Pi.single i 1) (0 : V → K) = 0 := by
    ext q
    simp [productVector196]
  rw [hz,map_zero,zero_add]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,mul_smul,Finset.sum_sub_distrib]
  have hsingle (t : U) : ∑ q, (Pi.single t (1:K) : U → K) q • F q v = F t v := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro q _ hqt
      have he : (Pi.single t (1:K) : U → K) q = 0 := Pi.single_eq_of_ne hqt _
      rw [he,zero_smul]
    · simp
  rw [←Finset.smul_sum,hsingle,hsingle,hv,sub_self]

#print axioms fullCoreMap_fixed_mark196
#print axioms fullCoreMap_scalar_lift196
#print axioms fullCoreMap_spare_product196
end RectangularH3.FortyEight.SmallWide
