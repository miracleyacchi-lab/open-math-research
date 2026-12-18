import ElevenFactorTransport

namespace RectangularH3.ElevenCore

theorem scalar_coordinate_expansion (v : Fin 9 × Fin 6 → ℂ) :
    v = ∑ p : Fin 9 × Fin 6,
      v p • scalarProduct (Pi.single p.1 1) (Pi.single p.2 1) := by
  classical
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, scalarProduct]
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hp
    have h : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
      by_contra hn
      push_neg at hn
      exact hp (Prod.ext hn.1.symm hn.2.symm)
    rcases h with h | h <;> simp [Pi.single_apply, h]
  · simp

theorem factorTransport_leftInverse
    (A C : Matrix (Fin 9) (Fin 9) ℂ)
    (B D : Matrix (Fin 6) (Fin 6) ℂ)
    (ha : C * A = 1) (hb : D * B = 1) :
    Function.LeftInverse (factorTransport C D) (factorTransport A B) := by
  intro v
  have hp (x : Fin 9 → ℂ) (y : Fin 6 → ℂ) :
      factorTransport C D (factorTransport A B (scalarProduct x y)) =
        scalarProduct x y := by
    rw [factorTransport_product, factorTransport_product,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ha, hb,
      Matrix.one_mulVec, Matrix.one_mulVec]
  conv_lhs => rw [scalar_coordinate_expansion v]
  simp only [map_sum, map_smul, hp]
  exact (scalar_coordinate_expansion v).symm

noncomputable def factorTransportEquiv
    (A C : Matrix (Fin 9) (Fin 9) ℂ)
    (B D : Matrix (Fin 6) (Fin 6) ℂ)
    (ha : C * A = 1) (hb : D * B = 1)
    (ha' : A * C = 1) (hb' : B * D = 1) :
    (Fin 9 × Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 9 × Fin 6 → ℂ) :=
  { factorTransport A B with
    invFun := factorTransport C D
    left_inv := factorTransport_leftInverse A C B D ha hb
    right_inv := factorTransport_leftInverse C A D B ha' hb' }

#print axioms factorTransportEquiv
end RectangularH3.ElevenCore
