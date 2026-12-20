import FiveCoreReserveProductIndependence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.FiveCorePoles.Cotangent

open scoped BigOperators
open Module

variable {I U V W Z H M J S : Type*}
  [Fintype I] [DecidableEq I] [Fintype H] [Fintype M] [Fintype J] [Fintype S]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

def thirdPureRow {N : Type*} [AddCommGroup N] [Module ℂ N]
    (x : I → ℂ) (y : N) : I → N := fun i => x i • y

omit [Fintype I] [DecidableEq I] in
@[simp] theorem thirdPureRow_zero {N : Type*} [AddCommGroup N] [Module ℂ N]
    (x : I → ℂ) : thirdPureRow x (0:N) = 0 := funext fun i => smul_zero (x i)

/-- The one marked radial record used by THIRD. The core, designated marks
and lifted scalar products span the kernel of one actual quotient.
The fixed marks are unchanged; a corrected scalar product uses the
same first factor in both components and uses only its own chosen slots. -/
theorem third_marked_radial_record
    (P : ((I → U) × (I → V)) →ₗ[ℂ] W × Z)
    (F : I → U →ₗ[ℂ] W) (C : I → V →ₗ[ℂ] W) (ψ : I → V →ₗ[ℂ] Z)
    (agree : ∀ x u v, P (thirdPureRow x u,thirdPureRow x v) = reserveProductImage F C ψ x u v)
    (cx : H → I → ℂ) (cy : H → U)
    (mark : M → I) (my : M → V)
    (spare : J → I) (base : J → I → ℂ) (sy : J → V)
    (owner : S → I) (slot : J → S → U) (scale : ℂ)
    (coreInd : LinearIndependent ℂ (fun h => thirdPureRow (cx h) (cy h)))
    (coreZero : ∀ h, reserveProductImage F C ψ (cx h) (cy h) 0 = 0)
    (markZero : ∀ m, reserveProductImage F C ψ (Pi.single (mark m) 1) 0 (my m) = 0)
    (scalarInd : LinearIndependent ℂ
      (Sum.elim (fun m => thirdPureRow (Pi.single (mark m) 1) (my m))
        (fun j => thirdPureRow (Pi.single (spare j) 1 + base j) (sy j))))
    (hslot : ∀ j l, F (spare j) (slot j l) = scale • F (owner l) (slot j l))
    (hscalar : ∀ j, (∑ i, ((Pi.single (spare j) (1:ℂ) : I → ℂ) + base j) i • ψ i (sy j)) = 0)
    (hload : ∀ j,
      (∑ l, (scale • F (owner l) (slot j l) + ∑ i, base j i • F i (slot j l))) =
      ∑ i, ((Pi.single (spare j) (1:ℂ) : I → ℂ) + base j) i • C i (sy j))
    (hcount : finrank ℂ (LinearMap.ker P) =
      Fintype.card H + Fintype.card (M ⊕ J)) :
    Submodule.span ℂ (Set.range
      (Sum.elim
        (fun h => (thirdPureRow (cx h) (cy h),0))
        (Sum.elim
          (fun m => (0,thirdPureRow (Pi.single (mark m) 1) (my m)))
          (fun j => (thirdPureRow (Pi.single (spare j) 1 + base j) (-(∑ l, slot j l)),
            thirdPureRow (Pi.single (spare j) 1 + base j) (sy j))))) ) = LinearMap.ker P := by
  let corr : M ⊕ J → I → U := Sum.elim (fun _ => 0)
    (fun j => thirdPureRow (Pi.single (spare j) 1 + base j) (-(∑ l, slot j l)))
  let sc : M ⊕ J → I → V := Sum.elim (fun m => thirdPureRow (Pi.single (mark m) 1) (my m))
    (fun j => thirdPureRow (Pi.single (spare j) 1 + base j) (sy j))
  have hzcore (h : H) : P (thirdPureRow (cx h) (cy h),0) = 0 := by
    simpa only [thirdPureRow_zero] using (agree (cx h) (cy h) (0 : V)).trans (coreZero h)
  have hzsc (s : M ⊕ J) : P (corr s,sc s) = 0 := by
    cases s with
    | inl m =>
      change P (0,thirdPureRow (Pi.single (mark m) 1) (my m)) = 0
      simpa only [thirdPureRow_zero] using (agree (Pi.single (mark m) 1) (0 : U) (my m)).trans (markZero m)
    | inr j =>
      change P (thirdPureRow (Pi.single (spare j) 1 + base j) (-(∑ l,slot j l)),
        thirdPureRow (Pi.single (spare j) 1 + base j) (sy j)) = 0
      rw [agree]
      exact three_slot_exact_scalar_lift F C ψ (spare j) (base j) (sy j)
        owner (slot j) scale (hslot j) (hscalar j) (hload j)
  have hf : (fun s : M ⊕ J => (corr s,sc s)) =
      Sum.elim (fun m => (0,thirdPureRow (Pi.single (mark m) 1) (my m)))
        (fun j => (thirdPureRow (Pi.single (spare j) 1 + base j) (-(∑ l,slot j l)),
          thirdPureRow (Pi.single (spare j) 1 + base j) (sy j))) := by
    funext s
    cases s <;> rfl
  rw [← hf]
  exact reserve_product_family_kernel P (fun h => thirdPureRow (cx h) (cy h))
    corr sc coreInd scalarInd hzcore hzsc hcount

#print axioms third_marked_radial_record
end RectangularH3.FiveCorePoles.Cotangent
