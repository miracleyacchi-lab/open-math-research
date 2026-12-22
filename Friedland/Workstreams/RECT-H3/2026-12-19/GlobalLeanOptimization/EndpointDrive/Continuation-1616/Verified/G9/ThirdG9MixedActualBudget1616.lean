import ThirdG9StepBDonorBudget0857
import ThirdG9NativeSpecialExactArea1057
import ThirdG9StepBMixedRoster0453
import Mathlib.Algebra.BigOperators.Intervals

namespace RectangularH3.ThirdG9

/-- Actual odd-u mixed demand: normal receivers pay D per pair; the
final ordinary half plus its outgoing bridge spends D/2+1 and the
special book spends the floor of its demand (not the ceiling). -/
theorem g9_mixed_cycle_actual_budget1616 {u v t q L R c a b : ℕ}
    (ht : 6≤t) (hqt : q≤t) (hL : 4*t≤L)
    (hLab : L+2=a+b) (ha : t≤a) (hab : a≤b) (htr : t≤R) (hbc : b<c)
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hOdd : ((t-1)*(L-t))%2=1) (hu : u%2=1) :
    let T := t*(t-1)/2
    let Tₛ := (t-q)*(t-q-1)/2
    let D := (t-1)*(L-t)
    let Dₛ := q*(L-2*t+q+1)
    Dₛ%2=1 ∧ (L-t+1)/2≤v-1 ∧ 6*T≤D ∧ 2*T<D/2+1 ∧
      (u/2)*D+(D/2+1)+Dₛ/2≤v*T+Tₛ := by
  dsimp only
  let z := t-q
  let T := t*(t-1)/2
  let Tₛ := z*(z-1)/2
  let D := (t-1)*(L-t)
  let Dₛ := q*(L-2*t+q+1)
  change Dₛ%2=1 ∧ (L-t+1)/2≤v-1 ∧ 6*T≤D ∧ 2*T<D/2+1 ∧
    (u/2)*D+(D/2+1)+Dₛ/2≤v*T+Tₛ
  have htL : t≤L := by omega
  have hz : (z:ℤ)=(t:ℤ)-q := by exact Nat.cast_sub hqt
  have h1 : (R:ℤ)=u+z+(v:ℤ)*t := by exact_mod_cast hR
  have h2 : (c:ℤ)=u+1+v := by exact_mod_cast hc
  have h3 : (a:ℤ)*b=R+(t:ℤ)*((L:ℤ)-t+1) := by
    have hh := congrArg (fun m : ℕ => (m:ℤ)) hGap
    push_cast [Nat.cast_sub htL] at hh
    exact hh.symm
  have h4 : (a:ℤ)*b*c≤(R:ℤ)*((L:ℤ)+c) := by exact_mod_cast hCritical
  have hD : (D:ℤ)=((t:ℤ)-1)*((L:ℤ)-t) := by
    dsimp only [D]; push_cast [Nat.cast_sub htL,Nat.cast_sub (by omega : 1≤t)]; rfl
  have hDs : (Dₛ:ℤ)=(q:ℤ)*((L:ℤ)-2*t+q+1) := by
    dsimp only [Dₛ]; push_cast [Nat.cast_sub (by omega : 2*t≤L)]; rfl
  have hMargin : (u:ℤ)*D+Dₛ≤(v:ℤ)*t*((t:ℤ)-1)+(z:ℤ)*((z:ℤ)-1) := by
    rw [hD,hDs,hz]
    have hm := sub_nonneg.mpr h4
    rw [h3,h1,h2,hz] at hm
    nlinarith only [hm]
  have hT : 2*T=t*(t-1) := by
    dsimp only [T]
    rw [←Finset.sum_range_id,←Finset.sum_range_id_mul_two t,Nat.mul_comm]
  have hTs : 2*Tₛ=z*(z-1) := by
    dsimp only [Tₛ]
    rw [←Finset.sum_range_id,←Finset.sum_range_id_mul_two z,Nat.mul_comm]
  have h4n : u*D+Dₛ≤ v*t*(t-1)+z*(z-1) := by
    have hcast : ((u*D+Dₛ:ℕ):ℤ) ≤ ((v*t*(t-1)+z*(z-1):ℕ):ℤ) := by
      by_cases hz0 : z=0
      · simp [hz0,Nat.cast_sub (by omega : 1≤t)] at hMargin ⊢
        exact hMargin
      · push_cast [Nat.cast_sub (by omega : 1≤z),Nat.cast_sub (by omega : 1≤t)]
        exact hMargin
    exact_mod_cast hcast
  rw [Nat.mul_assoc v t (t-1),←hT,←hTs,←Nat.mul_left_comm 2 v T,←Nat.mul_add] at h4n
  have hEvenT : t%2=0 := by
    by_contra h
    have hZ : (t-1)%2=0 := by omega
    have hO := hOdd
    rw [Nat.mul_mod,hZ] at hO
    simp at hO
  have hOddL : L%2=1 := by
    by_contra h
    have hZ : (L-t)%2=0 := by omega
    have hO := hOdd
    rw [Nat.mul_mod,hZ] at hO
    simp at hO
  have hRprod : R-t=(a-t)*(b-t) := by
    have hh := (g9_native_special_exact_area1057 (q:=0) (by omega) ha (ha.trans hab) htr
      hLab hL hGap).1
    simpa using hh
  have hRpar : (R-t)%2=0 := by
    rw [hRprod,Nat.mul_mod]
    by_cases h : (a-t)%2=0
    · simp [h]
    · have hB : (b-t)%2=0 := by omega
      simp [hB]
  have htProd : (v*t)%2=0 := by rw [Nat.mul_mod,hEvenT]; simp
  have hqOdd : q%2=1 := by omega
  have hSpOdd : Dₛ%2=1 := by
    have hL' : (L-2*t+q+1)%2=1 := by omega
    dsimp [Dₛ]
    rw [Nat.mul_mod,hqOdd,hL']
  have hRoom : 3*(t*(t-1))≤D := by
    dsimp [D]
    rw [←Nat.mul_assoc,Nat.mul_comm (t-1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hRoom' : 6*T≤D := by omega
  have hOdd' : D%2=1 := hOdd
  have hV := (g9_stepB_donor_budget0857 (by omega) hqt hL (by omega) hR hc hGap hCritical).1
  have hSpare := g9_stepB_mixed_spare0453 u v t L c hc (by omega) hV hL hOddL
  refine ⟨hSpOdd,hSpare,hRoom',by omega,?_⟩
  have hu' : u=2*(u/2)+1 := by omega
  have hUD : u*D=2*((u/2)*D)+D := by
    conv_lhs => rw [hu']
    rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  rw [hUD] at h4n
  omega

end RectangularH3.ThirdG9
