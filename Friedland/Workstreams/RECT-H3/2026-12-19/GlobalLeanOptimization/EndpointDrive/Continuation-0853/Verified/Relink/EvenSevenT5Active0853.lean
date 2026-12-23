import EarlyActiveGate0338
import ThirdShiftCapacity102
import Plateau

namespace RectangularH3.Backwards107
open scoped Nat BigOperators
open EarlyTransport46

private def even7t5U0853 (i : Fin 7) : ℕ :=
  (#[2,1,2,1,1,1,1] : Array ℕ)[i.val]!

private def even7t5Perm0853 : Fin 7 ≃ Fin 7 where
  toFun := fun i => (#[2,4,6,0,1,3,5] : Array (Fin 7))[i.val]!
  invFun := fun i => (#[3,4,0,5,1,6,2] : Array (Fin 7))[i.val]!
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem expected_even_seven_t5_0853 {m : ℕ} (hm : 41≤m) :
    expected 7 (2*m) (2*m+10)=7*m+9 := by
  unfold expected
  rw [show 7+2*m+(2*m+10)-2=4*m+15 by omega]
  apply (ceil_eq_iff (by omega : 0<4*m+15) (by omega : 0<7*m+9)).mpr
  rw [show 7*m+9-1=7*m+8 by omega]
  constructor <;> nlinarith only [hm]

/-- A genuine arbitrary-width active permutation on the even a=7 fifth
positive diagonal. Three d=2 owners and four d=3 owners are sent once to
legal distinct targets. No finite width enumeration and no new geometry
hypothesis: the exact old Gate is supplied. -/
theorem even_seven_t5_active_hit0853 {m : ℕ} (hm : 41≤m) :
    activePermutationHit0338 7 (2*m) (2*m+10) := by
  unfold activePermutationHit0338
  rw [expected_even_seven_t5_0853 hm]
  let u := even7t5U0853
  let M (i : Fin 7) := m+u i
  let ρ := even7t5Perm0853
  let d (i : Fin 7) := u i+u (finRotate 7 i)
  have hU : ∀ i,1≤u i ∧ u i≤2 := by decide +kernel
  have htotal : (∑ i,u i)=9 := by decide +kernel
  have hD : ∀ i,d i≤3 := by decide +kernel
  have hLeg : ∀ i,i≠ρ i ∧ finRotate 7 i≠ρ i := by decide +kernel
  have hSize : ∀ g,2*d (ρ.symm g)+1≤10-(u g+u ((finRotate 7).symm g)) := by decide +kernel
  have hPay : ∀ g,5≤u g+u ((finRotate 7).symm g)+d (ρ.symm g) := by decide +kernel
  have hR : (∑ i,M i)=7*m+9 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,htotal]
    rfl
  have hW (i : Fin 7) : activeWidth0338 M (2*m) i=d i := by
    unfold activeWidth0338
    dsimp only [M,d]
    omega
  refine ⟨M,ρ,hR,hLeg,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [hW]
    have hd := hD i
    dsimp [M]
    omega
  · intro g
    have hg := hU g
    dsimp [M]
    omega
  · intro g
    have h1 := hU g
    have h2 := hU ((finRotate 7).symm g)
    dsimp [M]
    omega
  · intro g
    dsimp [M]
    omega
  · intro g
    rw [hW]
    have hs := hSize g
    change 2*d (ρ.symm g)+1≤2*m+10-((m+u g)+(m+u ((finRotate 7).symm g)))
    omega
  · intro g
    let i := ρ.symm g
    let t := 2*m+10-(M g+M ((finRotate 7).symm g))
    have h1 := hU g
    have h2 := hU ((finRotate 7).symm g)
    have ht : 6≤t := by dsimp [t,M]; omega
    change (activeWidth0338 M (2*m) i+1)*((M i+t-1)/t)≤2*m-M g
    rw [hW]
    have hMi : M i≤m+1+1 := by have := hU i; dsimp [M]; omega
    have hceil := directFour_ceil_width102 (by decide : 0<6) ht hMi
    have hn : d i+1≤4 := by have := hD i; omega
    apply (Nat.mul_le_mul hn hceil).trans
    dsimp [M]
    omega
  · intro g
    let i := ρ.symm g
    let U := u g
    let V := u ((finRotate 7).symm g)
    let D := d i
    have hU' : 1≤U ∧ U≤2 := hU g
    have hV' : 1≤V ∧ V≤2 := hU ((finRotate 7).symm g)
    have hPay' : 5≤U+V+D := hPay g
    change (((2*m-(m+U))*(2*m+10-((m+U)+(m+V))) : ℕ):ℤ) -
      (((7*m+9)-(m+U)-(m+V) : ℕ):ℤ) ≤
      ((activeWidth0338 M (2*m) i * (m+u i) : ℕ):ℤ)
    rw [hW]
    change _ ≤ ((D*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul, Nat.cast_sub (show m+U≤2*m by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+10 by omega),
      Nat.cast_sub (show m+V≤7*m+9-(m+U) by omega),
      Nat.cast_sub (show m+U≤7*m+9 by omega)]
    push_cast
    have hDiff : 0≤(m:ℤ)*((U:ℤ)+V+D-5) :=
      mul_nonneg (Int.natCast_nonneg _) (by omega)
    have hConst : 0≤(U:ℤ)*(10-U-V) :=
      mul_nonneg (by omega) (by omega)
    have hPos : 0≤(D:ℤ)*(u i : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hRest : (U:ℤ)+V≤9 := by omega
    nlinarith only [hDiff,hConst,hPos,hRest]

theorem even_seven_t5_grid0853 {m : ℕ} (hm : 41≤m) :
    GridSpan 7 (2*m) (2*m+10) (expected 7 (2*m) (2*m+10)) :=
  grid_of_active_gate0338 (by decide) (even_seven_t5_active_hit0853 hm)

#print axioms expected_even_seven_t5_0853
#print axioms even_seven_t5_active_hit0853
#print axioms even_seven_t5_grid0853
end RectangularH3.Backwards107
