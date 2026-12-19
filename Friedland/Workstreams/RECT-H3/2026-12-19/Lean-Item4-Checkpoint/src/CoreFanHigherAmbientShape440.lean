import CoreFanHigherActualRational439

namespace RectangularH3.FortyEight.SmallWide

theorem higher_ambient_equiv440 {a b c q d : ℕ} (ha : 13≤a)
    (hp : 2*q+1≤a) (hk : q+2≤b) (hd : d+1=b-(q+2)) :
    Nonempty (Fin (expected a b c) ⊕ Fin (deficit a b c) ≃
      HigherFirst432 (2*q+1) (a-(2*q+1)) × HigherSecond432 (q+2) d) := by
  have hD : 0<a+b+c-2 := by omega
  have hRle : expected a b c≤a*b := by
    apply (ceilDiv_le_iff_le_mul hD).mpr
    rw [Nat.mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left (a*b) (by omega)
  have hx : 2*q+1+(a-(2*q+1))=a := by omega
  have hy : q+2+(d+1)=b := by omega
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [HigherFirst432,HigherSecond432,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hx,hy]
  unfold deficit
  omega

#print axioms higher_ambient_equiv440
end RectangularH3.FortyEight.SmallWide
