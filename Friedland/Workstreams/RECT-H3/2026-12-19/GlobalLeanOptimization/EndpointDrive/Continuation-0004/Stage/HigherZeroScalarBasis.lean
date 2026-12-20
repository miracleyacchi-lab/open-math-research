import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

namespace RectangularH3.LowDeficit
open scoped BigOperators
open Module

variable {K A S Y : Type*} [Field K] [Fintype A] [DecidableEq A]
    [DecidableEq S] [DecidableEq Y]

/-- In the original t=0 branch the scalar map is zero. A base coordinate
can be kept as a marked product (none) or assigned to one spare row.
This shear changes only unused spare-row coordinates. -/
noncomputable def higherZeroScalarShear (assign : A → Y → Option S) :
    ((A ⊕ S) × Y → K) ≃ₗ[K] ((A ⊕ S) × Y → K) where
  toFun f := fun ij => match ij with
    | (.inl a,y) => f (.inl a,y)
    | (.inr s,y) => f (.inr s,y) + ∑ a, if assign a y = some s then f (.inl a,y) else 0
  invFun f := fun ij => match ij with
    | (.inl a,y) => f (.inl a,y)
    | (.inr s,y) => f (.inr s,y) - ∑ a, if assign a y = some s then f (.inl a,y) else 0
  left_inv f := by
    ext ⟨i,y⟩
    cases i <;> simp
  right_inv f := by
    ext ⟨i,y⟩
    cases i <;> simp
  map_add' f g := by
    funext ⟨i,y⟩
    cases i with
    | inl a => rfl
    | inr s =>
      change (f (.inr s,y)+g (.inr s,y)) +
        (∑ a, if assign a y = some s then f (.inl a,y)+g (.inl a,y) else 0) = _
      have h : ∀ a, (if assign a y = some s then f (.inl a,y)+g (.inl a,y) else 0) =
          (if assign a y = some s then f (.inl a,y) else 0)+
          (if assign a y = some s then g (.inl a,y) else 0) := by
        intro a
        split <;> simp_all
      simp only [h,Finset.sum_add_distrib]
      change _ = (f (.inr s,y)+ _) + (g (.inr s,y)+ _)
      abel
  map_smul' c f := by
    funext ⟨i,y⟩
    cases i with
    | inl a => rfl
    | inr s =>
      change c * f (.inr s,y) +
        (∑ a, if assign a y = some s then c * f (.inl a,y) else 0) =
        c * (f (.inr s,y) + ∑ a, if assign a y = some s then f (.inl a,y) else 0)
      have h : ∀ a, (if assign a y = some s then c * f (.inl a,y) else 0) =
          c * (if assign a y = some s then f (.inl a,y) else 0) := by
        intro a
        split <;> simp_all
      simp only [h,← Finset.mul_sum,mul_add]

variable [Fintype S] [Fintype Y]

/-- One basis of the whole scalar matrix space, retaining all designated
marks. The two descriptions below identify literally the pure products. -/
noncomputable def higherZeroScalarBasis (assign : A → Y → Option S) :
    Basis ((A ⊕ S) × Y) K ((A ⊕ S) × Y → K) :=
  (Pi.basisFun K ((A ⊕ S) × Y)).map (higherZeroScalarShear assign)

theorem higher_zero_basis_base (assign : A → Y → Option S) (a : A) (y : Y)
    (i : A ⊕ S) (z : Y) :
    higherZeroScalarBasis (K := K) assign (.inl a,y) (i,z) =
      ((if i = .inl a then (1:K) else 0) +
        (if (assign a y).map Sum.inr = some i then (1:K) else 0)) *
        (if z=y then 1 else 0) := by
  classical
  rw [higherZeroScalarBasis,Basis.map_apply,Pi.basisFun_apply]
  by_cases h : z=y
  · subst z
    cases i with
    | inl b =>
      have hOpt : (assign a y).map (Sum.inr : S → A ⊕ S) ≠ some (.inl b) := by
        cases assign a y <;> simp
      simp [higherZeroScalarShear,Pi.single_apply,Prod.ext_iff,eq_comm,hOpt]
    | inr s =>
      change (Pi.single ((Sum.inl a,y) : (A ⊕ S) × Y) (1:K) (.inr s,y) +
        ∑ z, if assign z y = some s then
          Pi.single ((Sum.inl a,y) : (A ⊕ S) × Y) (1:K) (.inl z,y) else 0) = _
      have hsum :
          (∑ z, if assign z y = some s then
            Pi.single ((Sum.inl a,y) : (A ⊕ S) × Y) (1:K) (.inl z,y) else 0) =
            if assign a y = some s then (1:K) else 0 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro z _ hz
          have hne : ((Sum.inl a,y) : (A ⊕ S) × Y) ≠ (Sum.inl z,y) := by
            intro hh
            exact hz ((Sum.inl.inj (congrArg Prod.fst hh)).symm)
          simp [Pi.single_apply,hne]
        · simp
      rw [hsum]
      cases hh : assign a y <;> simp [Pi.single_apply,hh]
  · have h' : y≠z := Ne.symm h
    cases i <;> simp_all [higherZeroScalarShear,Pi.single_apply,Prod.ext_iff]

theorem higher_zero_basis_spare (assign : A → Y → Option S) (s : S) (y : Y)
    (i : A ⊕ S) (z : Y) :
    higherZeroScalarBasis (K := K) assign (.inr s,y) (i,z) =
      (if i = .inr s then 1 else 0) * (if z=y then 1 else 0) := by
  classical
  rw [higherZeroScalarBasis,Basis.map_apply,Pi.basisFun_apply]
  have hh : ∀ (x : A ⊕ S), ((Sum.inr s,y) : (A ⊕ S) × Y) = (x,z) ↔
      x = Sum.inr s ∧ z = y := by
    intro x
    rw [Prod.ext_iff,eq_comm,show y=z ↔ z=y from eq_comm]
  cases i <;> by_cases h : z=y <;>
    simp_all [higherZeroScalarShear,Pi.single_apply]

#print axioms higherZeroScalarBasis
#print axioms higher_zero_basis_base
#print axioms higher_zero_basis_spare
end RectangularH3.LowDeficit
