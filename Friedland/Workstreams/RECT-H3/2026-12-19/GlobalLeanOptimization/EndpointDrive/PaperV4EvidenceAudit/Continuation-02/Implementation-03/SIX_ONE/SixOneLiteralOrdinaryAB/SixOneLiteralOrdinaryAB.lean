import SixOneLiteralBCBank
import SixOneGenuineArms142
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RectangularH3.FirstAxes.SixOne
open Polynomial Matrix
noncomputable section
variable {A B C L : Type*} [DecidableEq A] [DecidableEq B]

def literalOrdinaryA (y : L → B → ℂ) (z : L → C → ℂ) :
    Matrix (A × B × C) (L × A) ℂ[X] :=
  fun p c => Polynomial.C ((if p.1=c.2 then 1 else 0) * y c.1 p.2.1 * z c.1 p.2.2)

def literalOrdinaryB (base vel : L → A → ℂ) (z : L → C → ℂ) :
    Matrix (A × B × C) (L × B) ℂ[X] :=
  fun p c =>
    (Polynomial.C (base c.1 p.1) + X * Polynomial.C (vel c.1 p.1)) *
      Polynomial.C (if p.2.1=c.2 then 1 else 0) * Polynomial.C (z c.1 p.2.2)

omit [DecidableEq B] in
theorem literalOrdinaryA_mem (base vel : L → A → ℂ) (y : L → B → ℂ)
    (z : L → C → ℂ) (δ : ℂ) (c : L × A) :
    ((literalOrdinaryA y z).map (evalRingHom δ)).col c ∈
      trueTangentSpan (fun l => radialFactor (base l) (vel l) δ) y z := by
  refine Submodule.subset_span (Or.inl ⟨c.1,fun a => if a=c.2 then 1 else 0,?_⟩)
  funext p
  simp only [Matrix.col, Matrix.transpose_apply, Matrix.map_apply, literalOrdinaryA,
    Polynomial.coe_evalRingHom, eval_C, simpleTensor]

omit [DecidableEq A] in
theorem literalOrdinaryB_mem (base vel : L → A → ℂ) (y : L → B → ℂ)
    (z : L → C → ℂ) (δ : ℂ) (c : L × B) :
    ((literalOrdinaryB base vel z).map (evalRingHom δ)).col c ∈
      trueTangentSpan (fun l => radialFactor (base l) (vel l) δ) y z := by
  refine Submodule.subset_span (Or.inr (Or.inl ⟨c.1,fun b => if b=c.2 then 1 else 0,?_⟩))
  funext p
  simp only [Matrix.col, Matrix.transpose_apply, Matrix.map_apply, literalOrdinaryB,
    Polynomial.coe_evalRingHom, eval_C, eval_add, eval_mul, eval_X, simpleTensor,
    radialFactor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq B] in
theorem literalOrdinaryA_readback {K : A → Type*}
    (P : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : L → B → ℂ) (z : L → C → ℂ) (δ : ℂ) (c : L × A)
    (r : SixOneLiteralOwner.ownerIndex A C K) :
    SixOneLiteralOwner.flatOwnerQ P (((literalOrdinaryA y z).map (evalRingHom δ)).col c) r =
      if r.1=c.2 then P r.1 (y c.1) r.2.1 * z c.1 r.2.2 else 0 := by
  have hcol : ((literalOrdinaryA y z).map (evalRingHom δ)).col c =
    fun q => (if q.1=c.2 then 1 else 0) * y c.1 q.2.1 * z c.1 q.2.2 := by
    funext p
    simp only [Matrix.col,Matrix.transpose_apply,Matrix.map_apply,literalOrdinaryA,
      Polynomial.coe_evalRingHom,eval_C]
  rw [hcol, SixOneLiteralOwner.flatOwnerQ_simple P (fun a => if a=c.2 then 1 else 0)]
  split <;> simp_all

omit [DecidableEq A] in
theorem literalOrdinaryB_readback {K : A → Type*}
    (P : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (base vel : L → A → ℂ) (z : L → C → ℂ) (c : L × B)
    (r : SixOneLiteralOwner.ownerIndex A C K) :
    SixOneLiteralOwner.flatOwnerQ P (((literalOrdinaryB base vel z).map (evalRingHom 0)).col c) r =
      base c.1 r.1 * P r.1 (fun b => if b=c.2 then 1 else 0) r.2.1 * z c.1 r.2.2 := by
  have hcol : ((literalOrdinaryB base vel z).map (evalRingHom 0)).col c =
    fun q => base c.1 q.1 * (if q.2.1=c.2 then 1 else 0) * z c.1 q.2.2 := by
    funext p
    simp only [Matrix.col,Matrix.transpose_apply,Matrix.map_apply,literalOrdinaryB,
      Polynomial.coe_evalRingHom,eval_C,eval_add,eval_mul,eval_X,zero_mul,add_zero]
  rw [hcol]
  exact SixOneLiteralOwner.flatOwnerQ_simple P (base c.1)
    (fun b => if b=c.2 then 1 else 0) (z c.1) r

#print axioms literalOrdinaryA_mem
#print axioms literalOrdinaryB_mem
#print axioms literalOrdinaryA_readback
#print axioms literalOrdinaryB_readback
end
end RectangularH3.FirstAxes.SixOne
