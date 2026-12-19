import CoreFanHigherShear207
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.Prod

/-! The graph summand of HIGHER §3 has genuine rank-one generators
in the physical row indices. This is the exact form of both the
initial residual lift and each eigenvector step. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap

variable {K I : Type*} [Field K]
  {V Q D : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q] [AddCommGroup D] [Module K D]

/-- The new coordinate is the actual appended row, not an extra
coordinate of the quotient. -/
def higherPhysicalRows207 (uv : (I → V) × V) : Option I → V
  | none => uv.2
  | some i => uv.1 i

theorem higherAppendRankOne207
    (f : (I → V) →ₗ[K] Q) (correction : V →ₗ[K] (I → V)) (q : V →ₗ[K] D)
    (v : LinearMap.ker q) (a : I → K) (ha : ∀ i, correction v.val i = a i • v.val) :
    let lifted := (higherAppendKernel207 f correction q).symm (0,v)
    higherPhysicalRows207 lifted.val =
      fun i => (Option.elim i (1 : K) (fun j => -a j)) • v.val := by
  intro lifted
  funext i
  cases i with
  | none =>
    change v.val = (1:K) • v.val
    rw [one_smul]
  | some i =>
    change (0 : I → V) i - correction v.val i = (-a i) • v.val
    rw [ha i]
    simp

/-- A single eigenvector matches the two physical old rows of the
intermediate path. No rank or spectrum is asserted by this reduction. -/
theorem higherEigenCorrection207 [DecidableEq I]
    (A : V →ₗ[K] V) (prev donor : I) (v : V) (lam : K) (hv : A v = lam • v) :
    ∀ i, (Pi.single prev v : I → V) i + (Pi.single donor (A v) : I → V) i =
      ((if i=prev then 1 else 0) + if i=donor then lam else 0) • v := by
  intro i
  by_cases h₁ : i=prev <;> by_cases h₂ : i=donor <;>
    simp [Pi.single_apply, h₁, h₂, hv, add_smul]

#print axioms higherAppendRankOne207
#print axioms higherEigenCorrection207
end RectangularH3.FortyEight.SmallWide

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

variable {K I α β : Type*} [Field K]
  {V Q D : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q] [AddCommGroup D] [Module K D]

noncomputable def higherAppendBasis207
    (f : (I → V) →ₗ[K] Q) (correction : V →ₗ[K] (I → V)) (q : V →ₗ[K] D)
    (old : Basis α K (LinearMap.ker f)) (fresh : Basis β K (LinearMap.ker q)) :
    Basis (α ⊕ β) K (LinearMap.ker (higherAppendMap207 f correction q)) :=
  (old.prod fresh).map (higherAppendKernel207 f correction q).symm

/-- The new graph products, together with the old embedded products,
are a basis of the exact kernel, not just a family killed by the quotient. -/
theorem higherAppendBasis_new207
    (f : (I → V) →ₗ[K] Q) (correction : V →ₗ[K] (I → V)) (q : V →ₗ[K] D)
    (old : Basis α K (LinearMap.ker f)) (fresh : Basis β K (LinearMap.ker q))
    (j : β) (a : I → K) (ha : ∀ i, correction (fresh j).val i = a i • (fresh j).val) :
    higherPhysicalRows207 (higherAppendBasis207 f correction q old fresh (.inr j)).val =
      fun i => Option.elim i (1 : K) (fun k => -a k) • (fresh j).val := by
  have he : (old.prod fresh) (.inr j) = (0,fresh j) :=
    Prod.ext (Basis.prod_apply_inr_fst _ _ _) (Basis.prod_apply_inr_snd _ _ _)
  unfold higherAppendBasis207
  rw [Basis.map_apply, he]
  exact higherAppendRankOne207 f correction q (fresh j) a ha

#print axioms higherAppendBasis_new207
end RectangularH3.FortyEight.SmallWide
