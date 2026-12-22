import ThirdG9StepBDonorBudget0857
import Mathlib.Algebra.BigOperators.Intervals

namespace RectangularH3.ThirdG9

/-- Remaining half-weight + the special-source ceiling is supported
by the original critical margin on the exact nondivisible roster.
For an even number of normal receivers, one bridge is reserved per pair. -/
theorem g9_odd_normal_total_capacity1034 {u v t q L R c a b : ℕ}
    (ht : 2≤t) (hqt : q≤t) (hL : 4*t≤L)
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hOdd : ((t-1)*(L-t))%2=1) (hu : u%2=0) :
    let T := t*(t-1)/2
    let Tₛ := (t-q)*(t-q-1)/2
    let D := (t-1)*(L-t)
    let Dₛ := q*(L-2*t+q+1)
    (u/2)*(D/2+D/2+1)+(Dₛ+1)/2 ≤ v*T+Tₛ := by
  dsimp only
  let z := t-q
  let T := t*(t-1)/2
  let Tₛ := z*(z-1)/2
  let D := (t-1)*(L-t)
  let Dₛ := q*(L-2*t+q+1)
  change (u/2)*(D/2+D/2+1)+(Dₛ+1)/2 ≤ v*T+Tₛ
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
  have hd : D=D/2+D/2+1 := by change D%2=1 at hOdd; omega
  have hu' : u=2*(u/2) := by omega
  have hEq : u*D=2*((u/2)*(D/2+D/2+1)) := by
    conv_lhs => rw [hu',hd]
    rw [Nat.mul_assoc]
  rw [hEq] at h4n
  omega

end RectangularH3.ThirdG9
