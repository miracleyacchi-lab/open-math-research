import SevenFiveDelivery0338
import OuterShiftBudget2033
import ThirdFourFiniteDelivery102
import Coverage

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def sevenFiveExtra0338 (i : Fin 7) : ℕ :=
  if i.val=3 ∨ i.val=6 then 2 else 1

def sevenFiveWidth0338 (i : Fin 7) : ℕ :=
  sevenFiveExtra0338 i+sevenFiveExtra0338 (finRotate 7 i)

theorem sevenFiveCount0338 : (∑ i : Fin 7,sevenFiveExtra0338 i)=9 := by decide +kernel
theorem sevenFiveBounds0338 (i : Fin 7) :
    1≤sevenFiveExtra0338 i ∧ sevenFiveExtra0338 i≤2 := by
  have h : ∀ i : Fin 7, 1≤sevenFiveExtra0338 i ∧ sevenFiveExtra0338 i≤2 := by decide +kernel
  exact h i
theorem sevenFiveWidthBounds0338 (i : Fin 7) :
    2≤sevenFiveWidth0338 i ∧ sevenFiveWidth0338 i≤3 := by
  have h : ∀ i : Fin 7, 2≤sevenFiveWidth0338 i ∧ sevenFiveWidth0338 i≤3 := by decide +kernel
  exact h i
theorem sevenFivePairBounds0338 (g : Fin 7) :
    2≤sevenFiveExtra0338 g+sevenFiveExtra0338 ((finRotate 7).symm g) ∧
    sevenFiveExtra0338 g+sevenFiveExtra0338 ((finRotate 7).symm g)≤3 := by
  have h : ∀ g : Fin 7, 2≤sevenFiveExtra0338 g+sevenFiveExtra0338 ((finRotate 7).symm g) ∧
      sevenFiveExtra0338 g+sevenFiveExtra0338 ((finRotate 7).symm g)≤3 := by decide +kernel
  exact h g
theorem sevenFiveFourCharge0338 (g : Fin 7) :
    5≤sevenFiveWidth0338 ((thirdRotate102 7).symm g)+
      sevenFiveExtra0338 g+sevenFiveExtra0338 ((finRotate 7).symm g) := by
  have h : ∀ g : Fin 7, 5≤sevenFiveWidth0338 ((thirdRotate102 7).symm g)+
    sevenFiveExtra0338 g+sevenFiveExtra0338 ((finRotate 7).symm g) := by decide +kernel
  exact h g

theorem grid_seven_even_five_shift0338 {m : ℕ} (hm : 41≤m) :
    GridSpan 7 (2*m) (2*m+10) (7*m+9) := by
  let M (i : Fin 7) := m+sevenFiveExtra0338 i
  let w := sevenFiveWidth0338
  have hR : (∑ i,M i)=7*m+9 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sevenFiveCount0338]
    rfl
  apply grid_of_outer_shift_budget2033 (by decide : 4≤7) M hR id w
  · intro i
    have h := sevenFiveWidthBounds0338 i
    have h' := sevenFiveBounds0338 i
    change sevenFiveWidth0338 i+1≤m+sevenFiveExtra0338 i
    omega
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
  · intro i
    dsimp [M,w,sevenFiveWidth0338]
    omega
  · intro g i
    have h := sevenFivePairBounds0338 g
    have h' := sevenFiveWidthBounds0338 i
    dsimp [M,w]
    omega
  · intro g
    let i := (thirdRotate102 7).symm g
    let t := 2*m+10-(M g+M ((finRotate 7).symm g))
    change (w i+1)*((M i+t-1)/t)≤2*m-M g
    have ht : 7≤t := by have h := sevenFivePairBounds0338 g; dsimp [t,M]; omega
    have hMi : M i≤m+2 := by have h := sevenFiveBounds0338 i; dsimp [M]; omega
    have hw : w i+1≤4 := by have h := sevenFiveWidthBounds0338 i; dsimp [w]; omega
    have hcap : m-2≤2*m-M g := by have h := sevenFiveBounds0338 g; dsimp [M]; omega
    have hc := directFour_ceil_width102 (by decide : 0<7) ht hMi
    refine (Nat.mul_le_mul hw hc).trans ?_
    exact (show 4*((m+2+7-1)/7)≤m-2 by omega).trans hcap
  · intro g
    let i := (thirdRotate102 7).symm g
    let U := sevenFiveExtra0338 g
    let V := sevenFiveExtra0338 ((finRotate 7).symm g)
    let D := w i
    have hU := sevenFiveBounds0338 g
    have hV := sevenFiveBounds0338 ((finRotate 7).symm g)
    have hUV := sevenFivePairBounds0338 g
    have hD := sevenFiveWidthBounds0338 i
    have hcharge := sevenFiveFourCharge0338 g
    change 5≤D+U+V at hcharge
    change (((2*m-(m+U))*(2*m+10-((m+U)+(m+V))) : ℕ):ℤ) -
      (((7*m+9)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+sevenFiveExtra0338 i):ℕ):ℤ)
    exact seven_five_numeric_delivery0338 hm hU.2 hV.2 hcharge

#print axioms grid_seven_even_five_shift0338
end RectangularH3.EarlyTransport46
