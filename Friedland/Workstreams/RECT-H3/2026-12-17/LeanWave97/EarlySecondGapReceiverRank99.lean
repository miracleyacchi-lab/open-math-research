import EarlyPureReceivingFilled98
import EarlyPureProductRank98

namespace RectangularH3.EarlyTransport46
open Matrix
open scoped BigOperators

variable {r b s k f e : ℕ}

/-- The paper's receiver slot-load test supplies one rank witness in the
fixed receiving quotient on a shared raw marked chart. This theorem
uses the actual completed exterior lists and the coordinate-specialized
third-axis factors, not a rank assumption on a formal weight table. -/
theorem second_gap_receiver_actual_rank99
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
      Function.Surjective (fun u => vecMul u
        (pureSlottedProducts98 ((Packet.atFibre Y₀ U t) * Q) list)) := by
  obtain ⟨fill,list,t,hfill,ho,hkeep,hpart',hfill',hmin⟩ :=
    pure_receiver_with_exterior98 Y₀ U F Q hF hQ other compatible
      load cap outside reserved hsub D account demand part hpart
  exact ⟨fill,list,t,hfill,ho,hkeep,hpart',hfill',pure_slotted_products_full98 _ _ hmin⟩

#print axioms second_gap_receiver_actual_rank99
end RectangularH3.EarlyTransport46
