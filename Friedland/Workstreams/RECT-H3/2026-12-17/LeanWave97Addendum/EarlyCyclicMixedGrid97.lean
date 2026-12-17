import EarlyCyclicPivotPlan97
import EarlyMixedReceiverRank97

namespace RectangularH3.EarlyTransport46
open Matrix
open Centered.AmbientCharge

/-- Cyclic roster version of the mixed five-limit terminal. All own,
incoming and donor-pair labels are the canonical labels of one roster.
Only actual mixed-core source rows and their local ranks remain to verify. -/
theorem cyclic_grid_of_mixed_residual97 {a b c r : ℕ} (M : Fin a → ℕ)
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (s d : Fin r → ℂ) (hs : Function.Injective s) (order : Fin r → ℕ)
    (hord : Function.Injective order) (Vplain Vfill : Packet.ListOf r a)
    (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ)
    (H : ∀ g, Matrix (Fin c) (Fin (c-(M g+M (next.symm g)))) ℂ)
    (hF : ∀ g, Packet.QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) (F g))
    (hH : ∀ g, Packet.QuotientSplit (labelRows z (cyclicThirdLabel97 roster next g)) (H g))
    (honto : ∀ g, Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
      vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F g)))
    (T : Fin a → Type*) [∀ g, Fintype (T g)]
    (row : ∀ g, T g → Packet.Ambient a b c)
    (hRows : ∀ g j, row g j ∈ Packet.mixedCore (cyclicPivotFirst97 roster) y z
      (cyclicPivotFull97 roster next) d order Vplain Vfill)
    (hSupport : ∀ g j,
      jointProj (fun g => (F g)ᵀ) (fun g => (H g)ᵀ) (row g j) ∈ blockSupported g)
    (hRank : ∀ g, Function.Surjective (fun v : T g → ℂ => vecMul v
      (Matrix.of (fun j (q : Fin (b-M g) × Fin (c-(M g+M (next.symm g)))) =>
        jointProj (fun g => (F g)ᵀ) (fun g => (H g)ᵀ) (row g j) ⟨g,q⟩)))) :
    GridSpan a b c r := by
  let _ : Fintype (CyclicPivotIndex97 M) := by unfold CyclicPivotIndex97; infer_instance
  let p := cyclicPivotPlan97 roster next s hs
  apply grid_of_genuine_mixed_rank97 _ y z _ s d order Vplain Vfill hord p M
    (fun g => M g + M (next.symm g))
    (fun g => cyclicPivotLabel97 roster g) (cyclicThirdLabel97 roster next)
    (fun g i => ?_) F H hF hH (fun g i => ?_) T row hRows hSupport hRank
  · change Pi.single (roster.symm (roster ⟨g,i⟩)).1 1 = _
    rw [roster.symm_apply_apply]
  · let q := (finSumFinEquiv (m:=M g) (n:=M (next.symm g))).symm i
    have hq : cyclicThirdLabel97 roster next g i =
        Sum.elim (cyclicPivotLabel97 roster g) (cyclicPivotLabel97 roster (next.symm g)) q := rfl
    rw [hq]
    cases q with
    | inl j =>
      left
      change Pi.single (roster.symm (roster ⟨g,j⟩)).1 1 = _
      rw [roster.symm_apply_apply]
    | inr j =>
      right
      refine ⟨M (next.symm g),fun k => ⟨next.symm g,j,k⟩,fun _ => rfl,?_,?_⟩
      · change Pi.single (next (roster.symm (roster ⟨next.symm g,j⟩)).1) 1 = _
        rw [roster.symm_apply_apply,next.apply_symm_apply]
      · exact honto g

#print axioms cyclic_grid_of_mixed_residual97
end RectangularH3.EarlyTransport46
