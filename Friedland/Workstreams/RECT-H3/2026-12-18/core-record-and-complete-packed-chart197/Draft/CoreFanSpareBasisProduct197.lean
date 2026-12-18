import CoreFanProductKernel196
import CoreFanRecordIndependence195
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Given the spare-row basis completed from its private slots, the
actual products over *all* basis vectors are independent. Free first
factors are not used: their spare part is the single owning row. -/
namespace RectangularH3.FortyEight.SmallWide
open Module
open scoped BigOperators

variable {K U V Z S : Type*} [Field K] {J : S → Type*}

def spareProduct197 (_owner : S ↪ U) (first : (i : S) → J i → U → K)
    (base : (i : S) → Basis (J i) K (Z → K)) (i : Σ i, J i) : U × (V ⊕ Z) → K :=
  scalarCoreProduct196 (first i.1 i.2) 0 (base i.1 i.2)

theorem spareProduct_project197 [DecidableEq S] (owner : S ↪ U) (first : (i : S) → J i → U → K)
    (base : (i : S) → Basis (J i) K (Z → K))
    (h : ∀ i j t, first i j (owner t) = if t=i then 1 else 0)
    (i : Σ i, J i) (t : S) (z : Z) :
    spareProduct197 (V:=V) owner first base i (owner t,.inr z) =
      if t=i.1 then base i.1 i.2 z else 0 := by
  classical
  change first i.1 i.2 (owner t) * base i.1 i.2 z = _
  rw [h]
  split <;> simp

theorem spareProduct_independent197 [Fintype S] [∀ i, Fintype (J i)] (owner : S ↪ U) (first : (i : S) → J i → U → K)
    (base : (i : S) → Basis (J i) K (Z → K))
    [DecidableEq S]
    (h : ∀ i j t, first i j (owner t) = if t=i then 1 else 0) :
    LinearIndependent K (spareProduct197 (V:=V) owner first base) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc ij
  have hcoord (z : Z) := congrFun hc (owner ij.1,.inr z)
  have row : (∑ j, c ⟨ij.1,j⟩ • base ij.1 j) = 0 := by
    funext z
    have hz := hcoord z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      (show (Finset.univ : Finset (Σ i, J i)) = Finset.univ.sigma (fun i => (Finset.univ : Finset (J i))) by ext; simp),Finset.sum_sigma,spareProduct_project197 owner first base h] at hz
    rw [Finset.sum_eq_single ij.1] at hz
    · simpa only [if_pos rfl,one_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hz
    · intro other _ ne
      simp [Ne.symm ne]
    · simp
  exact Fintype.linearIndependent_iff.mp (base ij.1).linearIndependent
    (fun j => c ⟨ij.1,j⟩) row ij.2

#print axioms spareProduct_independent197
end RectangularH3.FortyEight.SmallWide
