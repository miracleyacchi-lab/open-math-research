import SixOneLiteralIntegratedM
import SixOneEpsLift145
import SixOneThirdRemoved
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators
noncomputable section
variable {A C : Type*} {K : A → Type*}

def ownerThirdIndex : ownerIndex A C K ≃ (Sigma K × C) where
  toFun r := (⟨r.1,r.2.1⟩,r.2.2)
  invFun r := ⟨r.1.1,(r.1.2,r.2)⟩
  left_inv := by rintro ⟨g,k,c⟩; rfl
  right_inv := by rintro ⟨⟨g,k⟩,c⟩; rfl

def ownerThirdCoords :
    (ownerIndex A C K → ℂ) ≃ₗ[ℂ] (Sigma K × C → ℂ) where
  toFun f r := f (ownerThirdIndex.symm r)
  invFun f r := f (ownerThirdIndex r)
  left_inv := by intro f; funext r; simp only [Equiv.symm_apply_apply]
  right_inv := by intro f; funext r; simp only [Equiv.apply_symm_apply]
  map_add' := by intro f g; rfl
  map_smul' := by intro a f; rfl

def actualThirdQ {L : Type*}
    (R : A → Set L) (z : L → C → ℂ) :
    (ownerIndex A C K → ℂ) →ₗ[ℂ]
      ((g : Sigma K) → (C → ℂ) ⧸ SixOneThirdRemoved.removed (fun r : Sigma K => R r.1) z g) :=
  (SixOneThirdRemoved.thirdQ (fun r : Sigma K => R r.1) z).comp
    ownerThirdCoords.toLinearMap

theorem actualThird_hthird {L I : Type*} [Fintype A] [∀ g,Fintype (K g)]
    (R : A → Set L) (z : L → C → ℂ)
    (M : (I → ℂ) →ₗ[ℂ] (ownerIndex A C K → ℂ))
    [DecidableEq (Sigma K)]
    (h : ∀ (g : Sigma K) j, j ∈ R g.1 → ∃ w,
      ownerThirdCoords (M w) = (SixOneThirdRemoved.stripe g) (z j))
    (t : ownerIndex A C K → ℂ) (ht : actualThirdQ R z t = 0) :
    ∃ w, M w = t := by
  classical
  let Q : (I → ℂ) →ₗ[ℂ] (Sigma K × C → ℂ) := ownerThirdCoords.toLinearMap.comp M
  obtain ⟨w,hw⟩ := SixOneThirdRemoved.thirdQ_kernel (fun r : Sigma K => R r.1) z Q
    (ownerThirdCoords t) ht h
  exact ⟨w,ownerThirdCoords.injective hw⟩
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualThird_hthird
