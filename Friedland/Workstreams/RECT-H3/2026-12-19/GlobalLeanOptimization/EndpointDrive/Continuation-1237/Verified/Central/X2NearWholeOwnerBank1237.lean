import X2NearTaggedPhysical1237

namespace RectangularH3.X2
open G29OneTarget
open scoped BigOperators

variable {a b c r m n d : ℕ} {T I J : Type*} [Fintype T] [Fintype J] [DecidableEq J]

/-- The original Horner weights use only basic labels. On the *whole*
owner basis they extend by zero at all extra labels, without changing
any of the native columns. This is the bank needed for a full ambient
pair pivot, not just the basic subset. -/
theorem near_whole_owner_quartic1237
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : Fin m ⊕ T → Fin r) (pn : Fin n → Fin r)
    (s : Fin m ⊕ T → ℂ) (dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
    (ρ : ℂ) (h : Fin m ⊕ T) (w : Fin m → ℂ) (v : Fin n → ℂ)
    (e : Fin (Fintype.card (Fin m ⊕ T)) ≃ Fin m ⊕ T) :
    quarticCompensated0245 y z p e pn s dir tilt ρ h
      (fun j => (Sum.elim w (fun _ => 0)) (e j)) v =
    quarticCompensated0245 y z p Sum.inl pn s dir tilt ρ h w v := by
  let B (t : Fin m ⊕ T) := (Sum.elim w (fun _ => 0) t) •
    pureCyclic2258 (fun i => quarticRatio0203 (s t) (s h) * dir i) (y (p t)) (z (p h))
  have hsum : (∑ t, B (e t)) = ∑ t, B t :=
    Fintype.sum_equiv e (fun t => B (e t)) B (fun _ => rfl)
  unfold quarticCompensated0245
  apply congrArg (fun u => u + _)
  change (∑ t, B (e t)) = _
  rw [hsum, Fintype.sum_sum_type]
  simp [B]

/-- Exact equality is entrywise on the original receiving projection;
the ordinary bank and column labels have not been changed. -/
theorem near_whole_owner_receiver1237
    (g : Fin a) (P : (Fin b → ℂ) →ₗ[ℂ] (I → ℂ))
    (Q : (Fin c → ℂ) →ₗ[ℂ] (J → ℂ))
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : Fin m ⊕ T → Fin r) (pn : Fin n → Fin r)
    (s : Fin m ⊕ T → ℂ) (dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
    (ρ : ℂ) (w : Fin d → Fin m → ℂ) (v : Fin d → Fin n → ℂ)
    (e : Fin (Fintype.card (Fin m ⊕ T)) ≃ Fin m ⊕ T) :
    nearNativePhysical0922 g P Q y z p e pn s dir tilt
      (fun k j => (Sum.elim (w k) (fun _ => 0)) (e j)) v ρ =
    nearNativePhysical0922 g P Q y z p Sum.inl pn s dir tilt w v ρ := by
  ext i j
  cases j with
  | inl h => rfl
  | inr q =>
    change actualReceiverEquiv0134 (quarticPhysicalRead0245 g P Q _) i =
      actualReceiverEquiv0134 (quarticPhysicalRead0245 g P Q _) i
    rw [near_whole_owner_quartic1237]

theorem near_whole_owner_cancel1237
    (y : Fin r → Fin b → ℂ) (p : Fin m ⊕ T → Fin r)
    (w : Fin m → ℂ) (e : Fin (Fintype.card (Fin m ⊕ T)) ≃ Fin m ⊕ T)
    (i : Fin b) :
    (∑ j, (Sum.elim w (fun _ => 0)) (e j) * y (p (e j)) i) =
    ∑ j, w j * y (p (.inl j)) i := by
  let B (t : Fin m ⊕ T) := Sum.elim w (fun _ => 0) t * y (p t) i
  change (∑ j, B (e j)) = _
  rw [Fintype.sum_equiv e (fun t => B (e t)) B (fun _ => rfl), Fintype.sum_sum_type]
  simp [B]

#print axioms near_whole_owner_quartic1237
#print axioms near_whole_owner_receiver1237
#print axioms near_whole_owner_cancel1237
end RectangularH3.X2
