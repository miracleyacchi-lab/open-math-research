import EarlyActiveGate0338
import ThirdShiftCapacity102

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- The arithmetic slot-and-delivery proof for the two parity t=5
rosters. The actual owner lists and legal permutation are supplied by
the immediate even/odd consumers, in the same geometry gate. -/
theorem t5_active_of_roster0933 {a m p K : ℕ}
    (ha : 7≤a) (hm : 41≤m) (hp : p≤1)
    (u : Fin a → ℕ) (ρ : Fin a ≃ Fin a)
    (hU : ∀i,1≤u i ∧ u i≤2)
    (htotal : (∑i,u i)=K) (hK : a≤K)
    (hD : ∀ i,u i+u (finRotate a i)-p≤3)
    (hPrev : ∀ g,u g+u ((finRotate a).symm g)-p≤3)
    (hLeg : ∀ i,i≠ρ i ∧ finRotate a i≠ρ i)
    (hPay : ∀ g,5≤(u g+u ((finRotate a).symm g)-p)+
      (u (ρ.symm g)+u (finRotate a (ρ.symm g))-p))
    (hr : expected a (2*m+p) (2*m+p+a+3)=a*m+K) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a+3) := by
  unfold activePermutationHit0338
  rw [hr]
  let M (i : Fin a):=m+u i
  let d (i : Fin a):=u i+u (finRotate a i)-p
  have hR : (∑ i,M i)=a*m+K := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,htotal]
    rfl
  have hW (i : Fin a) : activeWidth0338 M (2*m+p) i=d i := by
    unfold activeWidth0338
    dsimp only [M,d]
    omega
  refine ⟨M,ρ,hR,hLeg,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [hW]
    have hd := hD i
    dsimp [M,d]
    omega
  · intro g
    have hg := hU g
    dsimp [M]
    omega
  · intro g
    have h1 := hU g
    have h2 := hU ((finRotate a).symm g)
    dsimp [M]
    omega
  · intro g
    have h1 := hU g
    have h2 := hU ((finRotate a).symm g)
    dsimp [M]
    omega
  · intro g
    rw [hW]
    have h := hD (ρ.symm g)
    have hprev := hPrev g
    have h1 := hU g
    have h2 := hU ((finRotate a).symm g)
    dsimp [M,d]
    omega
  · intro g
    let i := ρ.symm g
    let t := 2*m+p+a+3-(M g+M ((finRotate a).symm g))
    have hprev := hPrev g
    have ht : 6≤t := by dsimp [t,M]; omega
    change (activeWidth0338 M (2*m+p) i+1)*((M i+t-1)/t)≤2*m+p-M g
    rw [hW]
    have hMi : M i≤m+1+1 := by have := hU i; dsimp [M]; omega
    have hceil := directFour_ceil_width102 (by decide : 0<6) ht hMi
    have hn : d i+1≤4 := by have := hD i; dsimp [d]; omega
    apply (Nat.mul_le_mul hn hceil).trans
    have := hU g
    dsimp [M]
    omega
  · intro g
    let i := ρ.symm g
    let U := u g
    let V := u ((finRotate a).symm g)
    let D := d i
    have hU' : 1≤U ∧ U≤2 := hU g
    have hV' : 1≤V ∧ V≤2 := hU ((finRotate a).symm g)
    have hPay' : 5≤U+V-p+D := hPay g
    have ham : 7*m≤a*m := Nat.mul_le_mul_right m ha
    change (((2*m+p-(m+U))*(2*m+p+a+3-((m+U)+(m+V))) : ℕ):ℤ) -
      (((a*m+K)-(m+U)-(m+V) : ℕ):ℤ) ≤
      ((activeWidth0338 M (2*m+p) i * (m+u i) : ℕ):ℤ)
    rw [hW]
    change _ ≤ ((D*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul, Nat.cast_sub (show m+U≤2*m+p by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+p+a+3 by omega),
      Nat.cast_sub (show m+V≤a*m+K-(m+U) by omega),
      Nat.cast_sub (show m+U≤a*m+K by omega)]
    push_cast
    have hDiff : 0≤(m:ℤ)*((U:ℤ)+V-p+D-5) :=
      mul_nonneg (Int.natCast_nonneg _) (by omega)
    have hConst : 0≤((U:ℤ)-p)*(a+3+p-U-V) :=
      mul_nonneg (by omega) (by omega)
    have hPos : 0≤(D:ℤ)*(u i : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hRest : (U:ℤ)+V≤K := by omega
    nlinarith only [hDiff,hConst,hPos,hRest]

#print axioms t5_active_of_roster0933
end RectangularH3.Backwards107
