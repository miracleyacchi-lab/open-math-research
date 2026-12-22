import FiveCoreThirdMarkedRecordRelink1300
import Mathlib.LinearAlgebra.Basis.Prod

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent
open scoped BigOperators

variable {I U Y W H M J S : Type*}
  [Fintype I] [DecidableEq I] [Fintype S]
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup W] [Module ℂ W]

def higherRowSum {N : Type*} [AddCommGroup N] [Module ℂ N]
    (F : I → N →ₗ[ℂ] W) : (I → N) →ₗ[ℂ] W :=
  ∑ i, (F i).comp (LinearMap.proj i)

omit [DecidableEq I] in
theorem higherRowSum_pure {N : Type*} [AddCommGroup N] [Module ℂ N]
    (F : I → N →ₗ[ℂ] W) (x : I → ℂ) (y : N) :
    higherRowSum F (thirdPureRow x y) = ∑ i, x i • F i y := by
  simp [higherRowSum,LinearMap.sum_apply,thirdPureRow]

/-- Actual t=0 quotient on the original two scalar/core parts of every row. -/
def higher_t0_quotient (F : I → U →ₗ[ℂ] W) (C : I → Y →ₗ[ℂ] W) :
    ((I → U) × (I → Y)) →ₗ[ℂ] W :=
  (higherRowSum F).comp (LinearMap.fst ℂ _ _) +
    (higherRowSum C).comp (LinearMap.snd ℂ _ _)

/-- HIGHER §3 at t=0, the full kernel basis of one actual quotient.
The prescribed scalar basis is the same fixed-mark and spare-row basis
used to calculate all loads. No assumed whole-kernel count or assumed
comparison to a different ambient quotient. -/
theorem higher_t0_same_quotient_kernel_basis
    (F : I → U →ₗ[ℂ] W) (C : I → Y →ₗ[ℂ] W)
    (core : Basis H ℂ (LinearMap.ker (higherRowSum F)))
    (scalar : Basis (M ⊕ J) ℂ (I → Y))
    (mark : M → I) (my : M → Y)
    (spare : J → I) (base : J → I → ℂ) (sy : J → Y)
    (owner : S → I) (slot : J → S → U) (scale : ℂ)
    (smark : ∀ m, scalar (.inl m) = thirdPureRow (Pi.single (mark m) 1) (my m))
    (sspare : ∀ j, scalar (.inr j) = thirdPureRow (Pi.single (spare j) 1 + base j) (sy j))
    (fixed : ∀ m, higherRowSum C (scalar (.inl m)) = 0)
    (hslot : ∀ j l, F (spare j) (slot j l) = scale • F (owner l) (slot j l))
    (hload : ∀ j, (∑ l, (scale • F (owner l) (slot j l) + ∑ i, base j i • F i (slot j l))) =
      ∑ i, ((Pi.single (spare j) (1:ℂ) : I → ℂ) + base j) i • C i (sy j)) :
    ∃ B : Basis (H ⊕ (M ⊕ J)) ℂ (LinearMap.ker (higher_t0_quotient F C)),
      (∀ h, (B (.inl h)).val = ((core h).val,0)) ∧
      (∀ m, (B (.inr (.inl m))).val = (0,thirdPureRow (Pi.single (mark m) 1) (my m))) ∧
      (∀ j, (B (.inr (.inr j))).val =
        (thirdPureRow (Pi.single (spare j) 1 + base j) (-(∑ l,slot j l)),
          thirdPureRow (Pi.single (spare j) 1 + base j) (sy j))) := by
  let corr : M ⊕ J → I → U := Sum.elim (fun _ => 0)
    (fun j => thirdPureRow (Pi.single (spare j) 1 + base j) (-(∑ l,slot j l)))
  let A := scalar.constr ℂ corr
  have ha (r : M ⊕ J) : A (scalar r) = corr r := scalar.constr_basis ℂ corr r
  have hb (r : M ⊕ J) : higherRowSum F (A (scalar r)) + higherRowSum C (scalar r) = 0 := by
    rw [ha]
    cases r with
    | inl m => simpa [corr] using fixed m
    | inr j =>
      rw [sspare j]
      change higherRowSum F (thirdPureRow (Pi.single (spare j) 1 + base j) (-(∑ l,slot j l))) +
        higherRowSum C (thirdPureRow (Pi.single (spare j) 1 + base j) (sy j)) = 0
      rw [higherRowSum_pure,higherRowSum_pure]
      simpa [reserveProductImage] using congrArg Prod.fst
        (three_slot_exact_scalar_lift F C (fun _ => (0 : Y →ₗ[ℂ] ℂ))
          (spare j) (base j) (sy j) owner (slot j) scale (hslot j) (by simp) (hload j))
  have hA' : (higherRowSum F).comp A + higherRowSum C = 0 := by
    apply scalar.ext
    exact hb
  have hA (v : I → Y) : higherRowSum F (A v) + higherRowSum C v = 0 :=
    congrArg (fun m : (I → Y) →ₗ[ℂ] W => m v) hA'
  let L : (LinearMap.ker (higherRowSum F) × (I → Y)) ≃ₗ[ℂ]
      LinearMap.ker (higher_t0_quotient F C) :=
    { toFun := fun p => ⟨((p.1 : I → U) + A p.2,p.2),by
        change higherRowSum F ((p.1 : I → U) + A p.2) + higherRowSum C p.2 = 0
        rw [map_add,LinearMap.mem_ker.mp p.1.property,zero_add,hA]⟩
      invFun := fun p => (⟨p.val.1 - A p.val.2,by
        have hp : higherRowSum F p.val.1 + higherRowSum C p.val.2 = 0 := p.property
        change higherRowSum F (p.val.1 - A p.val.2) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr ((eq_neg_of_add_eq_zero_left hp).trans
          (eq_neg_of_add_eq_zero_left (hA p.val.2)).symm)⟩,p.val.2)
      left_inv := by
        intro p
        apply Prod.ext
        · exact Subtype.ext (add_sub_cancel_right _ _)
        · rfl
      right_inv := by intro p; apply Subtype.ext; exact Prod.ext (sub_add_cancel _ _) rfl
      map_add' := by
        intro p q
        apply Subtype.ext
        apply Prod.ext
        · change (p.1.val + q.1.val) + A (p.2+q.2) = (p.1.val+A p.2)+(q.1.val+A q.2)
          rw [map_add]
          abel
        · rfl
      map_smul' := by
        intro c p
        apply Subtype.ext
        apply Prod.ext
        · change c • p.1.val + A (c • p.2) = c • (p.1.val + A p.2)
          rw [map_smul,smul_add]
        · rfl }
  refine ⟨(core.prod scalar).map L, ?_,?_,?_⟩
  · intro h
    have he : (core.prod scalar) (.inl h) = (core h,0) :=
      Prod.ext (core.prod_apply_inl_fst scalar h) (core.prod_apply_inl_snd scalar h)
    rw [Basis.map_apply,he]
    change ((core h).val + A 0,0) = _
    rw [map_zero,add_zero]
  · intro m
    have he : (core.prod scalar) (.inr (.inl m)) = (0,scalar (.inl m)) :=
      Prod.ext (core.prod_apply_inr_fst scalar _) (core.prod_apply_inr_snd scalar _)
    rw [Basis.map_apply,he]
    change (0 + A (scalar (.inl m)),scalar (.inl m)) = _
    rw [zero_add,ha,smark]
    rfl
  · intro j
    have he : (core.prod scalar) (.inr (.inr j)) = (0,scalar (.inr j)) :=
      Prod.ext (core.prod_apply_inr_fst scalar _) (core.prod_apply_inr_snd scalar _)
    rw [Basis.map_apply,he]
    change (0 + A (scalar (.inr j)),scalar (.inr j)) = _
    rw [zero_add,ha,sspare]
    rfl

#print axioms higher_t0_same_quotient_kernel_basis
end RectangularH3.LowDeficit
