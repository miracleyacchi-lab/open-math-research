import PacketOverflowSection

namespace RectangularH3.Packet.Overflow
open Matrix MvPolynomial
noncomputable section
variable {V : Type*} {n k m f e : ℕ}

/-- Raw incoming projected coefficients of an ordinary relation. -/
def needs (u : Fin n → Fin k → ℂ) (z : Fin n → Fin e → ℂ)
    (q : Fin n → ℂ) (j : Fin e) (i : Fin k) : ℂ :=
  ∑ t, (u t i * z t j) * q t

/-- The compressed coefficients from a **single** section at every slot.
Each receiver test supplies a block B_j, but none chooses its own lift. -/
def outputNumerator (F : Matrix (Fin k) (Fin m) (MvPolynomial V ℂ))
    (B : Fin e → Matrix (Fin f) (Fin m) (MvPolynomial V ℂ))
    (ix : Fin k ↪ Fin m) (i : Fin f) (k' : Fin k) (j : Fin e) :
    MvPolynomial V ℂ :=
  ((B j).submatrix id ix * (squarePart F ix).adjugate) i k'

theorem output_with_needs (F : Matrix (Fin k) (Fin m) (MvPolynomial V ℂ))
    (B : Fin e → Matrix (Fin f) (Fin m) (MvPolynomial V ℂ))
    (ix : Fin k ↪ Fin m) (p : V → ℂ)
    (u : Fin n → Fin k → ℂ) (z : Fin n → Fin e → ℂ)
    (q : Fin n → ℂ) (i : Fin f) :
    (∑ j, ((B j).map (eval p)).mulVec
      (lifted F ix p (needs u z q j)) i) =
      ∑ t, (∑ k', ∑ j,
        (eval p (outputNumerator F B ix i k' j) / eval p (squarePart F ix).det) *
          (u t k' * z t j)) * q t := by
  simp_rw [selected_output,Pi.smul_apply,smul_eq_mul]
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply,div_eq_mul_inv,needs,outputNumerator]
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k' _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms output_with_needs
end
end RectangularH3.Packet.Overflow
