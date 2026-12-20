import SixOneLiteralOwner
import SixOneGenuineArms142
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {A B C : Type*} [DecidableEq A] [DecidableEq C] {L : A → Type*}

def ownRadialBase (l : Sigma L) : A → ℂ := fun a => if a = l.1 then 1 else 0

def literalOwnC (vel : Sigma L → A → ℂ) (y : Sigma L → B → ℂ) :
    Matrix (A × B × C) ((Sigma L) × C) ℂ[X] :=
  fun p s =>
    (Polynomial.C (ownRadialBase s.1 p.1) + X * Polynomial.C (vel s.1 p.1)) *
      Polynomial.C (y s.1 p.2.1) * Polynomial.C (if p.2.2 = s.2 then 1 else 0)

theorem literalOwnC_actual (vel : Sigma L → A → ℂ) (y : Sigma L → B → ℂ)
    (z : Sigma L → C → ℂ) (δ : ℂ) (s : (Sigma L) × C) :
    ((literalOwnC vel y).map (Polynomial.evalRingHom δ)).col s ∈
      trueTangentSpan (fun l => radialFactor (ownRadialBase l) (vel l) δ) y z := by
  refine Submodule.subset_span (Or.inr (Or.inr ⟨s.1,fun k => if k=s.2 then 1 else 0,?_⟩))
  funext p
  simp only [Matrix.col, Matrix.transpose_apply, Matrix.map_apply, literalOwnC, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    simpleTensor, radialFactor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

open Module
theorem literalOwnC_howner [Fintype A] [Fintype C] [∀ i,Fintype (L i)]
    {V : A → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (P : (i : A) → (B → ℂ) →ₗ[ℂ] V i)
    (Y : (i : A) → Basis (L i) ℂ (LinearMap.ker (P i)))
    (vel : Sigma L → A → ℂ)
    (T : A × B × C → ℂ) (hT : SixOneLiteralOwner.ownerQ P T = 0) :
    ∃ u, ((literalOwnC vel (fun l => (Y l.1 l.2).val)).map
      (Polynomial.evalRingHom 0)).mulVec u = T := by
  obtain ⟨z,hz⟩ := SixOneLiteralOwner.physical_owner_C_coordinates P Y T hT
  refine ⟨fun s => z s.1.1 s.1.2 s.2,?_⟩
  funext p
  rcases p with ⟨a,b,k⟩
  rw [hz a b k]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, literalOwnC,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, zero_mul, add_zero, ownRadialBase,
    Fintype.sum_prod_type, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single k]
  · by_cases h : a=i <;> simp [h]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp
#print axioms literalOwnC_actual
#print axioms literalOwnC_howner
end
end RectangularH3.FirstAxes.SixOne
