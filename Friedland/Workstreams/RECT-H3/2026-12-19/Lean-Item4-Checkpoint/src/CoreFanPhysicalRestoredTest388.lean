import CoreFanPhysicalPrivateJet373
import CoreFanPhysicalCellTest387

/-! Close the tested-rank seam from the intrinsic graph and scalar
derivative to the actual literal rows and columns. The extra variables
are the allowed fixed-label private basis generators (380–382). -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
open scoped Matrix
noncomputable section

variable {p s k B m u g : ℕ} {O T : Type} [Fintype O] [DecidableEq O]
  [AddCommGroup T] [Module ℂ T]

abbrev PhysicalPrivateGen388 (k B : ℕ) := Fin k → Matrix (Fin B) (Fin B) ℂ

def physicalMixedRestoreDerivative388
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L))) :
    (T × PhysicalPrivateGen388 k B) →ₗ[ℂ] (PhysicalMixedCell387 mark s B → O → ℂ) where
  toFun a c d := match c with
    | .inl s => (J a.1).1 (s,d)
    | .inr b => ((J a.1).2.val b.1 + F b.1 * a.2 b.1) d b.2
  map_add' := by
    intro x y
    funext c d
    cases c with
    | inl s => simp
    | inr b =>
      change ((J (x.1+y.1)).2.val b.1 + F b.1 * (x.2 b.1 + y.2 b.1)) d b.2 = _
      simp only [map_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply,Matrix.mul_add,Matrix.add_apply]
      abel
  map_smul' := by
    intro a x
    funext c d
    cases c with
    | inl s => simp
    | inr b =>
      change ((J (a • x.1)).2.val b.1 + F b.1 * (a • x.2 b.1)) d b.2 = _
      simp [map_smul, Matrix.mul_smul, mul_add]

theorem physical_mixed_restore_derivative_onto388
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L))) (hJ : Function.Surjective J) :
    Function.Surjective (physicalMixedRestoreDerivative388 mark F L J) := by
  intro y
  let sc : ReserveNonmark192 mark s × O → ℂ := fun j => y (.inl j.1) j.2
  let pr : FanPrivate344 (Fin k) O (Fin B) := fun i o j => y (.inr (i,j)) o
  obtain ⟨t,C,h⟩ := physical_private_mixed_deriv_onto373 F L J hJ (sc,pr)
  refine ⟨(t,C),?_⟩
  funext i o
  rcases i with i | ⟨i,j⟩
  · exact congrFun (congrArg Prod.fst h) (i,o)
  · exact congrFun (congrFun (congrFun (congrArg Prod.snd h) i) o) j

/-- The low-case tested rank follows from the checked intrinsic
graph+scalar derivative and the permitted row basis generators.
The cross vectors need only be independent before radial quotient. -/
theorem physical_restored_mixed_tests_onto388
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L))) (hJ : Function.Surjective J)
    (cross : Fin m × Fin u → PhysicalMixedDomain387 mark s B)
    (hc : LinearIndependent ℂ cross)
    (test : Fin m → (O → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (ht : ∀ i, Function.Surjective (test i)) :
    ∀ y : Fin m × Fin u → Fin g → ℂ, ∃ t : T × PhysicalPrivateGen388 k B, ∀ j,
      test j.1 ((Matrix.of (physicalMixedRestoreDerivative388 mark F L J t))ᵀ *ᵥ
        (physicalMixedCellReadout376 mark (cross j))) = y j :=
  physical_cell_record_tests_onto387 mark _ (physical_mixed_restore_derivative_onto388 mark F L J hJ)
    cross hc test ht

#print axioms physical_mixed_restore_derivative_onto388
#print axioms physical_restored_mixed_tests_onto388
end
end RectangularH3.FortyEight.SmallWide
