import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Basic
namespace SixOneLiteralOwner
open scoped BigOperators
open Module

def ownerQ {A B C : Type*} {V : A → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (P : (i : A) → (B → ℂ) →ₗ[ℂ] V i) :
    (A × B × C → ℂ) →ₗ[ℂ] ((i : A) → C → V i) where
  toFun := fun T i k => P i (fun b => T (i,b,k))
  map_add' := by intro x y; funext i k; exact map_add (P i) _ _
  map_smul' := by intro c T; funext i k; exact map_smul (P i) _ _

theorem physical_owner_C_coordinates {A B C : Type*} [Fintype A] [DecidableEq A]
    {V L : A → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Fintype (L i)]
    (P : (i : A) → (B → ℂ) →ₗ[ℂ] V i)
    (y : (i : A) → Basis (L i) ℂ (LinearMap.ker (P i)))
    (T : A × B × C → ℂ) (hT : ownerQ P T = 0) :
    ∃ z : (i : A) → L i → C → ℂ, ∀ a b k,
      T (a,b,k) = ∑ i, ∑ j, (if a = i then (y i j).val b else 0) * z i j k := by
  let Tk (i : A) (k : C) : LinearMap.ker (P i) :=
    ⟨fun b => T (i,b,k), LinearMap.mem_ker.mpr (congrFun (congrFun hT i) k)⟩
  refine ⟨fun i j k => (y i).repr (Tk i k) j, ?_⟩
  intro a b k
  rw [Finset.sum_eq_single a]
  · simp only [if_true]
    have h := (y a).sum_repr (Tk a k)
    have hv := congrArg (fun x : LinearMap.ker (P a) => x.val b) h
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, Tk] at hv
    simpa only [mul_comm] using hv.symm
  · intro i _ hia
    simp [Ne.symm hia]
  · simp

def ownerIndex (A C : Type*) (K : A → Type*) := Sigma (fun i : A => K i × C)

def ownerFlatten {A C : Type*} {K : A → Type*} :
    ((i : A) → C → K i → ℂ) ≃ₗ[ℂ] (ownerIndex A C K → ℂ) where
  toFun := fun f p => f p.1 p.2.2 p.2.1
  invFun := fun f i c k => f ⟨i,(k,c)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => by funext ⟨i,k,c⟩; rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def flatOwnerQ {A B C : Type*} {K : A → Type*}
    (P : (i : A) → (B → ℂ) →ₗ[ℂ] (K i → ℂ)) :
    (A × B × C → ℂ) →ₗ[ℂ] (ownerIndex A C K → ℂ) :=
  ownerFlatten.toLinearMap.comp (ownerQ P)

theorem flatOwnerQ_zero {A B C : Type*} {K : A → Type*}
    (P : (i : A) → (B → ℂ) →ₗ[ℂ] (K i → ℂ)) (T : A × B × C → ℂ) :
    flatOwnerQ P T = 0 ↔ ownerQ P T = 0 := by
  change ownerFlatten (ownerQ P T) = 0 ↔ _
  rw [← map_zero ownerFlatten, LinearEquiv.injective ownerFlatten |>.eq_iff]

#print axioms physical_owner_C_coordinates
#print axioms flatOwnerQ_zero
end SixOneLiteralOwner
