import PacketReceiverPatterns
import PacketReceiverMoving

namespace RectangularH3.Packet.VariableReceiver
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {P W : Type*} [Fintype P] {b c k e n : ℕ}

/-- Exact receiver condition using only total activated middle labels,
per-packet lengths, and the genuine ordinary/derivative row count. -/
theorem mixed_moving (M : P → ℕ) (F : P → Bool)
    (hm : ∑ p, (M p + 2) ≤ k) (he : ∀ p, M p+2≤e)
    (hn : k*e ≤ (∑ p, ((M p+2) + if F p then 2*(M p+1) else M p+2)) + n)
    (Y : Matrix (Fin k) (Fin b) (MvPolynomial W ℂ))
    (Z : Matrix (Fin e) (Fin c) (MvPolynomial W ℂ))
    (dy dz : MvPolynomial W ℂ) (w : W → ℂ)
    (hdy : eval w dy ≠ 0) (hdz : eval w dz ≠ 0)
    (hY : Function.Surjective ((Y.map (eval w)).map (fun z => z / eval w dy)).mulVec)
    (hZ : Function.Surjective ((Z.map (eval w)).map (fun z => z / eval w dz)).mulVec) :
    Chart (fun p : Local (fun i => M i+2) W n b c → ℂ =>
      eval p (rename Sum.inl (dy*dz)) ≠ 0 ∧
      Function.Surjective
        ((productMatrix (fun i => M i+2) (mixedEdges M F)).map
          (eval (value (fun i => M i+2) Y Z dy dz p))).mulVec) := by
  let mid : Labels (fun i => M i+2) ↪ Fin k :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).toEmbedding.trans (Fin.castLEEmb hm)
  exact local_moving _ _ mid he hn Y Z dy dz w hdy hdz hY hZ

#print axioms mixed_moving
end
end RectangularH3.Packet.VariableReceiver
