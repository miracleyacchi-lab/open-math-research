import AntiShort
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {n N F H k w d : ℕ}
theorem first_small (r : Fin (2*w)) : (firstId r).val < w := by
  simp only [firstId]
  split <;> omega

/-- Only the second LOW row contains a multiple of the first. -/
def shear (w : ℕ) (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :
    Table (2*w) H →ₗ[ℂ] Table (2*w) H where
  toFun v rj := if low=true ∧ w≤rj.1.val then
    op₁ p E (atRow v (firstId rj.1)) rj.2 else 0
  map_add' x y := by
    funext rj
    rw [show atRow (x+y) (firstId rj.1) = atRow x (firstId rj.1)+atRow y (firstId rj.1) from rfl]
    simp only [map_add,Pi.add_apply]
    split <;> simp
  map_smul' a x := by
    funext rj
    rw [show atRow (a • x) (firstId rj.1) = a • atRow x (firstId rj.1) from rfl]
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem shear_two (low : Bool) (p : Params n N F H) (E : BasisMap F k H)
    (x : Table (2*w) H) : shear w low p E (shear w low p E x)=0 := by
  funext ⟨r,j⟩
  have he : atRow (shear w low p E x) (firstId r)=0 := by
    funext i
    simp [atRow,shear,not_le.mpr (first_small r)]
  change (if low=true ∧ w≤r.val then
    op₁ p E (atRow (shear w low p E x) (firstId r)) j else 0)=0
  simp [he]

def correct (w : ℕ) (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :=
  LinearMap.id - shear w low p E

theorem correction (low : Bool) (p : Params n N F H) (E : BasisMap F k H)
    (x : Table (2*w) H) : correct w low p E (x+shear w low p E x)=x := by
  simp [correct,shear_two]

theorem no_loss (low : Bool) (p : Params n N F H) (E : BasisMap F k H) :
    Function.Injective (correct w low p E) := by
  have aux (x : Table (2*w) H) : correct w low p E x +
      shear w low p E (correct w low p E x) = x := by simp [correct,shear_two]
  intro x y h
  exact (aux x).symm.trans ((congrArg (fun z => z+shear w low p E z) h).trans (aux y))

theorem shear_entry (p : Params n N F H) (E : BasisMap F k H)
    (M : Matrix (Fin (2*w)) (Fin n) ℂ) (x : Table n H) (r : Fin (2*w)) (j : Fin H) :
    op₁ p E (atRow (up M x) r) j = ∑ i, coeff₁ p E (atRow x i) j*M r i := by
  have hu : atRow (up M x) r = ∑ i, M r i • atRow x i := by
    funext a
    simp [atRow,up,mulVec,dotProduct,Finset.sum_apply]
  rw [hu,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem short_zero (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H)
    (E : BasisMap F k H) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ) (x : Source n H k) :
    shortPath low t p E M D 0 x = up M x.1 + shear w low p E (up M x.1) := by
  funext ⟨r,j⟩
  rw [short_path low t ht,Pi.add_apply]
  change _ = (∑ i,M r i * x.1 (i,j)) + (if low=true ∧ w≤r.val then
    op₁ p E (atRow (up M x.1) (firstId r)) j else 0)
  rw [shear_entry]
  by_cases h : w≤r.val
  · have hs : secondId r=r := by
      apply Fin.ext
      simp [secondId,firstId,not_lt.mpr h,Nat.sub_add_cancel h]
    cases low <;>
      simp [short_formula _ _ t ht,isSecond,h,hs,sum_add_distrib,mul_comm]
  · have hf : firstId r=r := by
      apply Fin.ext
      simp [firstId,lt_of_not_ge h]
    cases low <;> simp [short_formula _ _ t ht,isSecond,h,hf,mul_comm]

theorem short_normal (low : Bool) (t : ℕ) (ht : 3≤t) (p : Params n N F H)
    (E : BasisMap F k H) (M : Matrix (Fin (2*w)) (Fin n) ℂ)
    (D : Matrix (Fin d) (Fin n) ℂ) (ε : ℂ) (x : Source n H k) :
    correct w low p E (shortPath low t p E M D ε x) = up M x.1 +
      ε • correct w low p E ((shortPath low t p E M D 1 - shortPath low t p E M D 0) x) := by
  rw [short_line low t ht p E M D ε,LinearMap.add_apply,LinearMap.smul_apply,map_add,
      map_smul,short_zero low t ht p E M D x,correction]
#print axioms short_normal
#print axioms no_loss
end
end ResearchVerification.Friedland.RectH2.Chain
