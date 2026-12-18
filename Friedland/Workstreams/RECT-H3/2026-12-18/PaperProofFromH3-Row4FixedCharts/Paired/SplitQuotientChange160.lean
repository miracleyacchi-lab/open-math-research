import SplitFrameChange160
import PacketQuotient

namespace RectangularH3.SmallWide.Split160
open Matrix RectangularH3.Packet RectangularH3.SmallWide.Split158
noncomputable section

variable {b s m d : ℕ}

theorem quotient_change (U : Matrix (Fin s) (Fin b) ℂ)
    (F G : Matrix (Fin b) (Fin (b-s)) ℂ) (hF : QuotientSplit U F) (hG : QuotientSplit U G) :
    ∃ C : Matrix (Fin (b-s)) (Fin (b-s)) ℂ, C.det ≠ 0 ∧ G=F*C := by
  obtain ⟨T,L,hL⟩ := hF.split
  obtain ⟨T',L',hL'⟩ := hG.split
  obtain ⟨Q,hQ⟩ := hF.lifted
  have hFG : F*(L*G)=G := by
    have h1 := congrArg (fun X => X*G) hL
    simpa only [Matrix.add_mul,Matrix.mul_assoc,hG.killed,Matrix.mul_zero,zero_add,Matrix.one_mul] using h1
  have hGF : G*(L'*F)=F := by
    have h1 := congrArg (fun X => X*F) hL'
    simpa only [Matrix.add_mul,Matrix.mul_assoc,hF.killed,Matrix.mul_zero,zero_add,Matrix.one_mul] using h1
  let C := L*G
  let D := L'*F
  have hCD : C*D=1 := by
    have he : (Q*F)*(C*D)=Q*F := by
      rw [Matrix.mul_assoc Q,← Matrix.mul_assoc F,hFG,hGF]
    rwa [hQ,Matrix.one_mul] at he
  have hdet := congrArg Matrix.det hCD
  rw [Matrix.det_mul,Matrix.det_one] at hdet
  exact ⟨C, fun h0 => by rw [h0,zero_mul] at hdet; exact zero_ne_one hdet, hFG.symm⟩

/-- In the reverse realization the quotient can be read back in the fixed
literal chart. Every fixed-frame donor coefficient is multiplied by the
same nonzero scalar; the support of each chosen coefficient is unchanged. -/
theorem donorFrame_change_of_quotients (U : Matrix (Fin s) (Fin b) ℂ)
    (F G : Matrix (Fin b) (Fin (b-s)) ℂ) (hF : QuotientSplit U F) (hG : QuotientSplit U G)
    (Y : Matrix (Fin m) (Fin b) ℂ) (E : Fin (b-s) ⊕ Fin d ≃ Fin m) :
    ∃ u : ℂ, u ≠ 0 ∧ donorFrame E (Y*G)=u • donorFrame E (Y*F) := by
  obtain ⟨C,hC,rfl⟩ := quotient_change U F G hF hG
  exact ⟨C.det,hC,by rw [← Matrix.mul_assoc,donorFrame_change]⟩

#print axioms quotient_change
#print axioms donorFrame_change_of_quotients
end
end RectangularH3.SmallWide.Split160
