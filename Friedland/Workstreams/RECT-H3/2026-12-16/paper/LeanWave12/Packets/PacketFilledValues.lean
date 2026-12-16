import PacketFilledMinor
import PacketOverflowOutput

namespace RectangularH3.Packet.Overflow
noncomputable section
variable {n k l m f : ℕ}

theorem filled_values
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (W : Fin m → ℂ)
    (anchor : Fin m → Fin m) (trace : Fin f ↪ Fin m × Fin m)
    (u : Fin n → Fin k → ℂ) (z : Fin n → Fin m → ℂ) (q : Fin n → ℂ)
    (i : Fin f) :
    anchored R W (anchor (trace i).1) (needs u z q (trace i).1) (trace i).2 =
      ∑ t, (∑ j, ∑ p, filledCoeff R W anchor trace i j p * (u t j * z t p)) * q t := by
  classical
  rw [← anchored_sum]
  simp only [filledCoeff,ite_mul, zero_mul, Fintype.sum_ite_eq, needs]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem prescribe_filled
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (W : Fin m → ℂ)
    (anchor : Fin m → Fin m) (trace : Fin f ↪ Fin m × Fin m)
    (raw : Raw n k l m → ℂ)
    (hRank : Function.Surjective
      ((tests (filledCoeff R W anchor trace)).map (MvPolynomial.eval raw)).mulVec)
    (d : Fin f → ℂ) :
    ∃ q : Fin n → ℂ,
      (∀ j p, ∑ t, raw (t,.inl j) * raw (t,.inr (.inl p)) * q t=0) ∧
      (∀ i, anchored R W (anchor (trace i).1)
        (needs (fun t j => raw (t,.inl j)) (fun t j => raw (t,.inr (.inr j))) q (trace i).1)
          (trace i).2 = d i) := by
  obtain ⟨q,hq,hd⟩ := extra_from_dependencies _ raw hRank d
  exact ⟨q,hq,fun i => (filled_values R W anchor trace _ _ q i).trans (hd i)⟩

#print axioms prescribe_filled
end
end RectangularH3.Packet.Overflow
