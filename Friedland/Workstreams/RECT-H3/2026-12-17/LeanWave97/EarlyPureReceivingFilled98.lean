import EarlyPureReceiverChart97
import CenteredExteriorDemand111

namespace RectangularH3.EarlyTransport46
open Matrix
open scoped BigOperators

variable {r b s k f e : ℕ}

/-- SECOND_GAP §1, one actual receiving quotient.  Complete the occupied
slots by unused exterior ordinary labels, and take every square slot
minor on the same middle data as the other designated open conditions.
No assumption of independent projected middle variables at different
slots is required. -/
theorem pure_receiver_with_exterior98
    (Y₀ : Matrix (Fin r) (Fin b) ℂ) (U : Matrix (Fin s) (Fin b) ℂ)
    (F : Matrix (Fin b) (Fin f) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hF : U * F = 0) (hQ : ∃ L : Matrix (Fin k) (Fin s) ℂ, L * (U * Q) = 1)
    (other : (Packet.SlotsVar r s → ℂ) → Prop) (compatible : Packet.Chart other)
    (load : Fin e → ℕ) (cap : ∀ z, load z ≤ k)
    (outside reserved : Finset (Fin r)) (hsub : reserved ⊆ outside)
    (D : ℕ) (account : (∑ z, load z) = reserved.card + D) (demand : e*k ≤ outside.card + D)
    (part : ∀ z, Fin (load z) ↪ Fin r)
    (hpart : ∀ z j, part z j ∈ reserved) :
    ∃ (fill : (Σ z : Fin e, Fin (k-load z)) ↪ Fin r)
      (list : Fin e → Fin k ↪ Fin r) (t : Packet.SlotsVar r s → ℂ),
      (∀ j, fill j ∈ outside ∧ fill j ∉ reserved) ∧ other t ∧
      Packet.atFibre Y₀ U t * F = Y₀ * F ∧
      (∀ z j, list z ((finCongr (Nat.add_sub_of_le (cap z))) (Fin.castAdd (k-load z) j)) = part z j) ∧
      (∀ z j, list z ((finCongr (Nat.add_sub_of_le (cap z))) (Fin.natAdd (load z) j)) = fill ⟨z,j⟩) ∧
      ∀ z, IsUnit (((Packet.atFibre Y₀ U t) * Q).submatrix (list z) id) := by
  obtain ⟨fill,hout,hnew⟩ := Centered.fill_unreserved_demand111 load cap outside reserved
    hsub D account demand
  let merge (z : Fin e) : (Fin (load z) ⊕ Fin (k-load z)) ↪ Fin r :=
    ⟨Sum.elim (part z) (fun j => fill ⟨z,j⟩),by
      intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl ((part z).injective h)
        | inr j =>
          change part z i = fill ⟨z,j⟩ at h
          exact (hnew ⟨z,j⟩ (h ▸ hpart z i)).elim
      | inr i =>
        cases y with
        | inl j =>
          change fill ⟨z,i⟩ = part z j at h
          exact (hnew ⟨z,i⟩ (h.symm ▸ hpart z j)).elim
        | inr j =>
          have he : (⟨z,i⟩ : Σ z : Fin e, Fin (k-load z)) = ⟨z,j⟩ := fill.injective h
          exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩
  let reindex (z : Fin e) : Fin (load z) ⊕ Fin (k-load z) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (cap z)))
  let list (z : Fin e) := (reindex z).symm.toEmbedding.trans (merge z)
  obtain ⟨t,ho,hkeep,hmin⟩ := pure_receiver_common_chart97 Y₀ U F Q hF hQ other compatible list
  refine ⟨fill,list,t,fun j => ⟨hout j,hnew j⟩,ho,hkeep,?_,?_,hmin⟩
  · intro z j
    change merge z ((reindex z).symm ((reindex z) (.inl j))) = part z j
    rw [Equiv.symm_apply_apply]
    rfl
  · intro z j
    change merge z ((reindex z).symm ((reindex z) (.inr j))) = fill ⟨z,j⟩
    rw [Equiv.symm_apply_apply]
    rfl

#print axioms pure_receiver_with_exterior98
end RectangularH3.EarlyTransport46
