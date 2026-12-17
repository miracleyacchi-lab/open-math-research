import PacketQuotient

/-! The exact front kernel for the joint middle/third quotient.
One actual middle-owner list and one actual third-pivot list
per receiver suffice; no dimensions-only identification is used. -/
namespace RectangularH3.Centered.AmbientCharge
open Matrix

noncomputable section

/-- Algebraic two-factor kernel: use the actual splitting of each
quotient to get an explicit sum of the middle and third arms. -/
theorem two_factor_kernel {b c s t : ℕ}
    {U : Matrix (Fin s) (Fin b) ℂ} {V : Matrix (Fin t) (Fin c) ℂ}
    {F : Matrix (Fin b) (Fin (b-s)) ℂ} {G : Matrix (Fin c) (Fin (c-t)) ℂ}
    (hf : Packet.QuotientSplit U F) (hg : Packet.QuotientSplit V G)
    (M : Matrix (Fin b) (Fin c) ℂ) (h : Fᵀ*M*G=0) :
    ∃ A : Matrix (Fin s) (Fin c) ℂ, ∃ B : Matrix (Fin b) (Fin t) ℂ,
      M=Uᵀ*A+B*V := by
  obtain ⟨T,L,hU⟩ := hf.split
  obtain ⟨S,N,hV⟩ := hg.split
  have ht : Uᵀ*Tᵀ+Lᵀ*Fᵀ=1 := by
    simpa only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_one] using
      congrArg Matrix.transpose hU
  let C := Lᵀ*Fᵀ*M
  have hc : C*G=0 := by
    calc
      C*G = Lᵀ*((Fᵀ*M)*G) := by simp only [C,Matrix.mul_assoc]
      _ = 0 := by rw [h,Matrix.mul_zero]
  refine ⟨Tᵀ*M,C*S,?_⟩
  calc
    M = 1*M := (Matrix.one_mul _).symm
    _ = Uᵀ*(Tᵀ*M)+C := by rw [←ht,Matrix.add_mul]; simp only [C,Matrix.mul_assoc]
    _ = Uᵀ*(Tᵀ*M)+C*(1 : Matrix (Fin c) (Fin c) ℂ) := by rw [Matrix.mul_one]
    _ = Uᵀ*(Tᵀ*M)+(C*S)*V := by
      rw [←hV,Matrix.mul_add,←Matrix.mul_assoc C S V,←Matrix.mul_assoc C G N,
        hc,Matrix.zero_mul,add_zero]


#print axioms two_factor_kernel
end
end RectangularH3.Centered.AmbientCharge
