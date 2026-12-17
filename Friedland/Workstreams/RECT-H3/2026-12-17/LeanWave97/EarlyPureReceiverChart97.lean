import PacketSpark

/-! SECOND_GAP §1: all the occupied physical slot ranks are cut on the
same available affine raw middle-coordinate chart, without choosing
one independently varying set of projected middle columns per slot. -/
namespace RectangularH3.EarlyTransport46
open Matrix

variable {r b s k f e : ℕ}

/-- Each prescribed slot list is a literal embedding of exterior labels.
The products lift from one common assignment of raw middle rows while
retaining the full marked equation (YF=Y₀F) and an existing chart on
the same raw affine parameters. -/
theorem pure_receiver_common_chart97
    (Y₀ : Matrix (Fin r) (Fin b) ℂ) (U : Matrix (Fin s) (Fin b) ℂ)
    (F : Matrix (Fin b) (Fin f) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hF : U * F = 0) (hQ : ∃ L : Matrix (Fin k) (Fin s) ℂ, L * (U * Q) = 1)
    (other : (Packet.SlotsVar r s → ℂ) → Prop) (compatible : Packet.Chart other)
    (list : Fin e → Fin k ↪ Fin r) :
    ∃ t, other t ∧ Packet.atFibre Y₀ U t * F = Y₀ * F ∧
      ∀ z, IsUnit (((Packet.atFibre Y₀ U t) * Q).submatrix (list z) id) := by
  have c := Packet.pull_projected Y₀ U Q hQ (Packet.spark_chart r k)
  obtain ⟨t,ht,hs⟩ := (compatible.pair c).ex
  refine ⟨t,ht,?_,fun z => hs (list z)⟩
  rw [Packet.atFibre,Matrix.add_mul,Matrix.mul_assoc _ U F,hF,Matrix.mul_zero,add_zero]

#print axioms pure_receiver_common_chart97
end RectangularH3.EarlyTransport46
