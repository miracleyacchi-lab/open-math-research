import EarlySecondGapReceiverRank99
import EarlyThirdSlotLift99

namespace RectangularH3.EarlyTransport46
open Matrix
open scoped BigOperators

variable {r b s k f e : ℕ}

/-- The rank witness is on one genuinely realized receiving chart:
fixed marked middle flags, actual completed label lists and one raw
third-factor matrix assigning each repeated evaluation consistently.
This is a one-receiver specialization, not yet the final lifting
through the common original-data tangent minor. -/
theorem second_gap_receiver_raw_rank100
    (Y₀ : Matrix (Fin r) (Fin b) ℂ) (U : Matrix (Fin s) (Fin b) ℂ)
    (F : Matrix (Fin b) (Fin f) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hF : U * F = 0) (hQ : ∃ L : Matrix (Fin k) (Fin s) ℂ, L * (U * Q) = 1)
    (other : (Packet.SlotsVar r s → ℂ) → Prop) (compatible : Packet.Chart other)
    (load : Fin e → ℕ) (cap : ∀ z, load z ≤ k)
    (outside reserved : Finset (Fin r)) (hsub : reserved ⊆ outside)
    (D : ℕ) (account : (∑ z, load z) = reserved.card + D) (demand : e*k ≤ outside.card + D)
    (part : ∀ z, Fin (load z) ↪ Fin r)
    (hpart : ∀ z j, part z j ∈ reserved) {c : ℕ}
    (Qz : Matrix (Fin c) (Fin e) ℂ) (Lz : Matrix (Fin e) (Fin c) ℂ)
    (hZ : Lz * Qz = 1)
    (ev : ((Σ z : Fin e, Fin (k-load z)) ↪ Fin r) → Fin e × Fin k → Fin r)
    (consistent : ∀ fill, (∀ j, fill j ∉ reserved) →
      ∀ a p, ev fill a = ev fill p → a.1 = p.1) :
    ∃ (fill : (Σ z : Fin e, Fin (k-load z)) ↪ Fin r)
      (list : Fin e → Fin k ↪ Fin r) (t : Packet.SlotsVar r s → ℂ)
      (Z : Matrix (Fin r) (Fin c) ℂ),
      (∀ j, fill j ∈ outside ∧ fill j ∉ reserved) ∧ other t ∧
      Packet.atFibre Y₀ U t * F = Y₀ * F ∧
      (∀ z j, list z ((finCongr (Nat.add_sub_of_le (cap z))) (Fin.castAdd (k-load z) j)) = part z j) ∧
      (∀ z j, list z ((finCongr (Nat.add_sub_of_le (cap z))) (Fin.natAdd (load z) j)) = fill ⟨z,j⟩) ∧
      Function.Surjective (fun u => vecMul u
        (fun a p : Fin e × Fin k => ((Packet.atFibre Y₀ U t) * Q) (list a.1 a.2) p.2 *
          (Z * Qz) (ev fill a) p.1)) := by
  obtain ⟨fill,list,t,hfill,ho,hkeep,hpart',hfill',hr⟩ :=
    second_gap_receiver_actual_rank99 Y₀ U F Q hF hQ other compatible
      load cap outside reserved hsub D account demand part hpart
  obtain ⟨Z,hZh⟩ := lift_actual_third_slots99 Qz Lz hZ (ev fill) (consistent fill (fun j => (hfill j).2))
    ((Packet.atFibre Y₀ U t) * Q) list
  refine ⟨fill,list,t,Z,hfill,ho,hkeep,hpart',hfill',?_⟩
  rw [hZh]
  exact hr

#print axioms second_gap_receiver_raw_rank100
end RectangularH3.EarlyTransport46
