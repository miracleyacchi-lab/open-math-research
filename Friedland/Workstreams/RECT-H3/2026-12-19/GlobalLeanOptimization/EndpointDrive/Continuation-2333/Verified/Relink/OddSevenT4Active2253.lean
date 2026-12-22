import PureCanonicalActive2253
import OuterShiftBudget2033
import Plateau
import Mathlib.Tactic.Linarith

namespace RectangularH3
open scoped Nat

theorem expected_odd_seven_t4_2253 {m : ℕ} (hm : 46≤m) :
    expected 7 (2*m+1) (2*m+10)=7*m+11 := by
  unfold expected
  rw [show 7+(2*m+1)+(2*m+10)-2=4*m+16 by omega]
  apply (ceil_eq_iff (show 0<4*m+16 by omega) (show 0<7*m+11 by omega)).mpr
  rw [show 7*m+11-1=7*m+10 by omega]
  constructor <;> nlinarith only [hm]

namespace EarlyTransport46
open scoped BigOperators

private def odd7t4u2253 (i : Fin 7) : ℕ := if i.val<4 then 2 else 1
private def odd7t4d2253 (i : Fin 7) : Fin 4 := (#[3,3,3,2,1,1,2] : Array (Fin 4))[i.val]!
private def odd7t4r2253 : Fin 7 ≃ Fin 7 := (thirdRotate102 7).trans (finRotate 7)

theorem grid_odd_seven_t4_2253 {m : ℕ} (hm : 46≤m) :
    GridSpan 7 (2*m+1) (2*m+10) (7*m+11) := by
  let u := odd7t4u2253
  let M (i : Fin 7) := m+u i
  let d := odd7t4d2253
  let w (j : Fin 4) := j.val
  let ρ := odd7t4r2253
  let Q := thirdShiftQuota102 ρ M d
  have hU : ∀ i,1≤u i ∧ u i≤2 := by decide +kernel
  have htotal : (∑ i,u i)=11 := by decide +kernel
  have hR : (∑ i,M i)=7*m+11 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,htotal]
    rfl
  have hW : ∀ i,(d i).val=u i+u (finRotate 7 i)-1 := by decide +kernel
  have hLeg : ∀ i,i≠ρ i ∧ finRotate 7 i≠ρ i := by decide +kernel
  have hSize : ∀ g,2*(d (ρ.symm g)).val+1≤10-(u g+u ((finRotate 7).symm g)) := by decide +kernel
  have hPay : ∀ g,5≤u g+u ((finRotate 7).symm g)+(d (ρ.symm g)).val := by decide +kernel
  have hpacket (i) : w (d i)+1≤M i := by
    have hi := (d i).isLt
    change (d i).val+1≤m+u i
    omega
  let plan := thirdShiftPhysicalPlan102 ρ M d (fun j => w j+1)
    (fun i g => i≠g ∧ finRotate 7 i≠g) hLeg (fun _ => Nat.succ_pos _) hpacket
  apply grid_of_canonical_pure_physical_plan_active2253 (by decide : 3≤7)
    M (roster_of_count102 M hR) d Q w plan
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
    have h1 := hU g
    have h2 := hU ((finRotate 7).symm g)
    dsimp [M]
    omega
  · intro i
    have hi := hW i
    have h1 := hU i
    have h2 := hU (finRotate 7 i)
    change (2*m+1)-(m+u (finRotate 7 i))+(d i).val=m+u i
    omega
  · intro g j hj
    have hh : j=d (ρ.symm g) := by
      by_contra h
      change 0 < (if d (ρ.symm g)=j then M (ρ.symm g) else 0) at hj
      simp [Ne.symm h] at hj
    subst j
    have h := hSize g
    have h1 := hU g
    have h2 := hU ((finRotate 7).symm g)
    change 2*(d (ρ.symm g)).val+1 ≤
      2*m+10-((m+u g)+(m+u ((finRotate 7).symm g)))
    omega
  · intro g
    let i := ρ.symm g
    let t := 2*m+10-(M g+M ((finRotate 7).symm g))
    have h1 := hU g
    have h2 := hU ((finRotate 7).symm g)
    have ht : 6≤t := by dsimp [t,M]; omega
    change (∑ j,(w j+1)*((Q j g+t-1)/t)) ≤ 2*m+1-M g
    rw [third_shift_weighted_slot102 ρ M d w g (by omega : 0<t)]
    have hMi : M i≤m+1+1 := by have := hU i; dsimp [M]; omega
    have hceil := directFour_ceil_width102 (by decide : 0<6) ht hMi
    have hD : w (d i)+1≤4 := by exact (d i).isLt
    have hprod := Nat.mul_le_mul hD hceil
    apply hprod.trans
    have h :=  hU g
    dsimp [M]
    omega
  · intro g
    rw [hR,third_shift_weighted_delivery102 ρ M d w]
    let i := ρ.symm g
    let U := u g
    let V := u ((finRotate 7).symm g)
    let D := (d i).val
    have hU' : 1≤U ∧ U≤2 := hU g
    have hV' : 1≤V ∧ V≤2 := hU ((finRotate 7).symm g)
    have hPay' : 5≤U+V+D := hPay g
    change (((2*m+1-(m+U))*(2*m+10-((m+U)+(m+V))) : ℕ):ℤ) -
      (((7*m+11)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul, Nat.cast_sub (show m+U≤2*m+1 by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+10 by omega),
      Nat.cast_sub (show m+V≤7*m+11-(m+U) by omega),
      Nat.cast_sub (show m+U≤7*m+11 by omega)]
    push_cast
    have hDiff : 0≤(m:ℤ)*((U:ℤ)+V+D-5) :=
      mul_nonneg (Int.natCast_nonneg _) (by omega)
    have hConst : 0≤((U:ℤ)-1)*(10-U-V) := mul_nonneg (by omega) (by omega)
    have hPos : 0≤(D:ℤ)*(u i : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hRest : (U:ℤ)+V≤11 := by omega
    nlinarith only [hDiff,hConst,hPos,hRest]

#print axioms RectangularH3.expected_odd_seven_t4_2253
#print axioms grid_odd_seven_t4_2253
end EarlyTransport46
end RectangularH3
