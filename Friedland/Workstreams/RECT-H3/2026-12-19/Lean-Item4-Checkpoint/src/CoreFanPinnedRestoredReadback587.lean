import CoreFanPinnedDirectJet583
import CoreFanPinnedRestoredCurve582

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial Filter
open scoped Topology Matrix
noncomputable section

private theorem restored_private_entry587 {L Q : Type} [Fintype L]
    (A : Matrix Q L ℂ) (J : Matrix L L ℂ) (o : Q) (j : L) :
    (∑ l, J l j • A.col l) o=(A*J) o j := by
  rw [Finset.sum_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- Recover exactly the restored physical array from the quotient cells.
The private row normalization and the row gauge appearing in the true
incidence are the same matrix product used in the derivative. -/
theorem pinned_restored_readback587 {p s k d r E : ℕ}
    (mark : Fin k ↪ Fin p)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : ℂ → HigherPinnedAmbient571 p s k d r E → ℂ)
    (P : Fin k → Matrix (Fin (d+1)) (Fin E) ℂ)
    (G : PhysicalPrivateGen388 k (d+1)) :
    let M (t : ℂ) := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (z t)))⁻¹
    let S (t : ℂ) (i : ReserveNonmark192 mark s × Fin E) :=
      M t i.2 (e.symm (higherOwnedCell574 mark (.inl i.1 : PhysicalMixedCell387 mark s (d+1))))
    let V (t : ℂ) : FanPrivate344 (Fin k) (Fin E) (Fin (d+1)) :=
      fun i o j => M t o (e.symm (.inl (mark i),.inr j))
    let B (t : ℂ) (i : Fin k) := (P i*V t i)⁻¹ * (1+t • G i)
    ∀ t, pinnedHigherArcCells583 mark e (z t) (B t)=pinnedRestoreCurve582 mark S V P G t := by
  dsimp only
  intro t
  funext cell o
  rcases cell with i | ⟨i,j⟩
  · rfl
  · exact restored_private_entry587 _ _ o j

#print axioms pinned_restored_readback587
end
end RectangularH3.FortyEight.SmallWide
