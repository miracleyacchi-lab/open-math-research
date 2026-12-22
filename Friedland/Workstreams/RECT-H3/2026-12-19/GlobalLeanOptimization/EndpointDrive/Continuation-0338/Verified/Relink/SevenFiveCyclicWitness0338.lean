import CyclicShiftNativeGate0338
import FirstAxis7EvenFiveShift0338
import FirstAxis7EvenFiveRank0338

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem seven_five_native_gate0338 {m : ℕ} (hm : 41≤m) :
    ∃ M : Fin 7 → ℕ, CyclicShiftNativeGate0338 7 (2*m) (2*m+10) (7*m+9) M := by
  let M (i : Fin 7) := m+sevenFiveExtra0338 i
  have hR : (∑ i,M i)=7*m+9 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sevenFiveCount0338]
    rfl
  have hW (i : Fin 7) : cyclicWidth0338 (2*m) M i=sevenFiveWidth0338 i := by
    dsimp [M,cyclicWidth0338,sevenFiveWidth0338]
    omega
  refine ⟨M,⟨hR,?_,?_,?_,?_,?_,?_⟩⟩
  · intro g
    have h := sevenFiveBounds0338 g
    dsimp [M]
    omega
  · intro g
    have h := sevenFivePairBounds0338 g
    dsimp [M]
    omega
  · intro g
    dsimp [M]
    omega
  · intro g i
    rw [hW]
    have h := sevenFivePairBounds0338 g
    have h' := sevenFiveWidthBounds0338 i
    dsimp [M]
    omega
  · intro g
    let i := (thirdRotate102 7).symm g
    let t := 2*m+10-(M g+M ((finRotate 7).symm g))
    change (cyclicWidth0338 (2*m) M i+1)*((M i+t-1)/t)≤2*m-M g
    rw [hW]
    have ht : 7≤t := by have h := sevenFivePairBounds0338 g; dsimp [t,M]; omega
    have hMi : M i≤m+2 := by have h := sevenFiveBounds0338 i; dsimp [M]; omega
    have hw : sevenFiveWidth0338 i+1≤4 := by have h := sevenFiveWidthBounds0338 i; omega
    have hcap : m-2≤2*m-M g := by have h := sevenFiveBounds0338 g; dsimp [M]; omega
    have hc := directFour_ceil_width102 (by decide : 0<7) ht hMi
    refine (Nat.mul_le_mul hw hc).trans ?_
    exact (show 4*((m+2+7-1)/7)≤m-2 by omega).trans hcap
  · intro g
    let i := (thirdRotate102 7).symm g
    let U := sevenFiveExtra0338 g
    let V := sevenFiveExtra0338 ((finRotate 7).symm g)
    let D := sevenFiveWidth0338 i
    have hU := sevenFiveBounds0338 g
    have hV := sevenFiveBounds0338 ((finRotate 7).symm g)
    have hcharge := sevenFiveFourCharge0338 g
    change 5≤D+U+V at hcharge
    change (((2*m-M g)*(2*m+10-(M g+M ((finRotate 7).symm g))) : ℕ):ℤ) -
      (((7*m+9)-M g-M ((finRotate 7).symm g) : ℕ):ℤ) ≤
        ((cyclicWidth0338 (2*m) M i*M i:ℕ):ℤ)
    rw [hW]
    change (((2*m-(m+U))*(2*m+10-((m+U)+(m+V))) : ℕ):ℤ) -
      (((7*m+9)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+sevenFiveExtra0338 i):ℕ):ℤ)
    exact seven_five_numeric_delivery0338 hm hU.2 hV.2 hcharge

#print axioms seven_five_native_gate0338
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
theorem seven_five_cyclic_hit0338 {m : ℕ} (hm : 41≤m) :
    cyclicShiftNativeHit0338 7 (2*m) (2*m+10) := by
  unfold cyclicShiftNativeHit0338
  rw [expected_seven_even_five0338 hm]
  exact EarlyTransport46.seven_five_native_gate0338 hm
#print axioms seven_five_cyclic_hit0338
end RectangularH3.Backwards107
