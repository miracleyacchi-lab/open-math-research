import CoreFanHigherReserve354
import CoreFanHigherActualShape350

/-! A concrete initial h-row configuration for the upper CORE_FANS branch.
The h-th row has identity first blocks and a coordinate projection onto
the final residual block. This disposes of both conditions on F. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

def higherCanonicalProjection355 {d D : ℕ} (hD : D≤d+1) :
    HigherV216 ℂ d →ₗ[ℂ] (Fin D → ℂ) where
  toFun v i := v (Fin.castLE hD i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem higherCanonicalProjection_onto355 {d D : ℕ} (hD : D≤d+1) :
    Function.Surjective (higherCanonicalProjection355 hD) := by
  intro y
  refine ⟨fun i => if hi : i.val<D then y ⟨i.val,hi⟩ else 0,?_⟩
  funext i
  change (if h : i.val<D then y ⟨i.val,h⟩ else 0)=y i
  simp only [dif_pos i.isLt]

def higherCanonicalFirst355 {m d D : ℕ} (hD : D≤d+1) : HigherUpperProj354 m d D :=
  (LinearMap.pi (fun _ : Fin m => LinearMap.id)).prod (higherCanonicalProjection355 hD)

theorem higherCanonical_onto355 {m d D : ℕ} (hD : D≤d+1) :
    Function.Surjective (higherProjection211 (higherCanonicalFirst355 (m:=m) hD)) :=
  higherCanonicalProjection_onto355 hD

theorem higherCanonical_inj355 {m d D : ℕ} (hD : D≤d+1) (i : Fin m) :
    Function.Injective ((higherBlock211 (higherCanonicalFirst355 (m:=m) hD) i).comp
      (higherProjection211 (higherCanonicalFirst355 (m:=m) hD)).ker.subtype) := by
  intro x y eq
  exact Subtype.ext eq

def higherCanonicalRows355 (q : ℕ) : HigherUpperRows354 q ≃ Fin (2*q+1) :=
  (Fintype.equivFin _).trans (finCongr (by rw [higherOneMarked_card216]; omega))

def higherCanonicalPrefix355 (q : ℕ) : Fin (q+1) ≃ Option (Fin q) :=
  (finCongr (by rw [Fintype.card_option,Fintype.card_fin])).trans (Fintype.equivFin _).symm

theorem higherCanonical_fiber355 [IsAlgClosed ℂ] {q d D E s T : ℕ}
    (hD : D≤d+1) (hQ : q*(d+1)+D=E) (hE : E≤(2*q+1)*(d+1))
    (mark : Fin (q+2) ↪ Fin (2*q+1)) (hT : q+2≤T) (cap : T*(q+1)≤d+1)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-(q+2)))
    (guard : MvPolynomial (ScalarGuardIndex199 mark s (HigherUpperOut354 q (d+1) D) ⊕
      HigherEndpointIndex210 (Fin q) d) ℂ) (hg : guard≠0) :
    ∃ x pt, coreFanRealizes199 mark
      (higherUpperAgrees354 (E:=E) (higherCanonicalRows355 q)
        (higherCanonicalPrefix355 q) (higherCanonicalFirst355 hD)) x pt ∧
      eval (Sum.elim x pt) guard ≠ 0 :=
  higherUpper_fiber354 (higherCanonicalRows355 q) (higherCanonicalPrefix355 q)
    (higherCanonicalFirst355 hD) (higherCanonical_onto355 hD) (higherCanonical_inj355 hD)
    hQ hE mark hT cap extra guard hg

#print axioms higherCanonical_fiber355
end
end RectangularH3.FortyEight.SmallWide
