import EvenT5GenericShape0933
import EvenT5GenericRank0933
import T5ActiveBudgetCommon0933

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

private theorem next_val_odd_t5_0933 {a : ℕ} (ha : 2≤a) (i : Fin a) :
    (finRotate a i).val = if i.val+1<a then i.val+1 else 0 := by
  let _ : NeZero a := ⟨by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<a by omega)]
  split_ifs with hi
  · exact Nat.mod_eq_of_lt hi
  · have hi' := i.isLt
    rw [show i.val+1=a by omega,Nat.mod_self]

/-- The complement roster in the odd-width fifth diagonal. Isolated low
owners replace the even-width isolated high owners. The inverse shift
sends every low preceding pair to a high donor. -/
theorem odd_t5_generic_active_of_rank0933 {a m : ℕ}
    (ha : 7≤a) (hm41 : 41≤m)
    (hrank : expected a (2*m+1) (2*m+a+4)=a*m+2*a-a/4) :
    activePermutationHit0338 a (2*m+1) (2*m+a+4) := by
  let q:=a/4
  have hq : 1≤q := by dsimp [q]; omega
  have hq2 : 2*q+2≤a := by dsimp [q]; omega
  have hq4 : 4*q≤a := by dsimp [q]; omega
  let u (i : Fin a):=3-EvenT5.U a q i
  let ρ := (EvenT5.perm a (q-1) (by omega)).symm
  have hU (i : Fin a) : 1≤u i ∧ u i≤2 := by
    have h:=EvenT5.u_bounds a q i
    dsimp [u]
    omega
  have hsum : (∑ i,u i)=2*a-q := by
    have hv (i : Fin a) : u i+EvenT5.U a q i=3 := by
      have h:=EvenT5.u_bounds a q i
      dsimp [u]
      omega
    have hsum' : (∑ i,(u i+EvenT5.U a q i))=3*a := by
      simp only [hv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change a * 3 = 3 * a
      exact Nat.mul_comm a 3
    rw [Finset.sum_add_distrib,EvenT5.u_sum (by omega)] at hsum'
    omega
  have hDp (i : Fin a) : u i+u (finRotate a i)-1=
      5-(EvenT5.U a q i+EvenT5.U a q (finRotate a i)) := by
    have h1:=EvenT5.u_bounds a q i
    have h2:=EvenT5.u_bounds a q (finRotate a i)
    dsimp [u]
    omega
  have hPp (g : Fin a) : u g+u ((finRotate a).symm g)-1=
      5-(EvenT5.U a q g+EvenT5.U a q ((finRotate a).symm g)) := by
    have h1:=EvenT5.u_bounds a q g
    have h2:=EvenT5.u_bounds a q ((finRotate a).symm g)
    dsimp [u]
    omega
  have hD (i : Fin a) : u i+u (finRotate a i)-1≤3 := by
    rw [hDp,EvenT5.u_pair hq hq2]
    split_ifs <;> omega
  have hPrev (g : Fin a) : u g+u ((finRotate a).symm g)-1≤3 := by
    rw [hPp,EvenT5.u_prev hq hq2]
    split_ifs <;> omega
  have hLeg (i : Fin a) : i≠ρ i ∧ finRotate a i≠ρ i := by
    have hi:=i.isLt
    have hv : (ρ i).val=
        if (2*(q-1)+1) ≤ i.val then i.val-(2*(q-1)+1)
        else i.val+(a-(2*(q-1)+1)) := rfl
    rw [show 2*(q-1)+1=2*q-1 by omega] at hv
    constructor
    · intro he
      have h:=congrArg Fin.val he
      rw [hv] at h
      split_ifs at h <;> omega
    · intro he
      have h:=congrArg Fin.val he
      rw [next_val_odd_t5_0933 (by omega),hv] at h
      split_ifs at h <;> omega
  have hPay (g : Fin a) : 5≤(u g+u ((finRotate a).symm g)-1)+
      (u (ρ.symm g)+u (finRotate a (ρ.symm g))-1) := by
    let i := ρ.symm g
    change 5≤(u g+u ((finRotate a).symm g)-1)+(u i+u (finRotate a i)-1)
    rw [hPp,hDp,EvenT5.u_prev hq hq2,EvenT5.u_pair hq hq2]
    by_cases hg : g.val<2*q
    · have hv : i.val=
          if g.val+(2*(q-1)+1)<a then g.val+(2*(q-1)+1)
          else g.val+(2*(q-1)+1)-a := rfl
      rw [show 2*(q-1)+1=2*q-1 by omega] at hv
      have hi : i.val=g.val+(2*q-1) := by
        rw [if_pos (by omega)] at hv
        exact hv
      have hclass : ¬(i.val<2*q-1 ∨ i.val+1=a) := by omega
      rw [if_pos hg,if_neg hclass]
    · rw [if_neg hg]
      split_ifs <;> decide
  have hr : expected a (2*m+1) (2*m+1+a+3)=a*m+(2*a-q) := by
    have h := hrank
    change expected a (2*m+1) (2*m+a+4)=a*m+2*a-q at h
    rw [show 2*m+1+a+3=2*m+a+4 by omega]
    omega
  have hh := t5_active_of_roster0933 (p:=1) (K:=2*a-q) ha hm41 (by decide) u ρ
    hU hsum (by omega) hD hPrev hLeg hPay hr
  rwa [show 2*m+1+a+3=2*m+a+4 by omega] at hh

theorem odd_t5_generic_active_hit0933 {a m : ℕ}
    (ha : 7≤a) (hm : 3*(a*a)≤m) :
    activePermutationHit0338 a (2*m+1) (2*m+a+4) := by
  have h49 : 7*7≤a*a := Nat.mul_le_mul ha ha
  exact odd_t5_generic_active_of_rank0933 ha (by omega) (expected_odd_t5_generic0933 ha hm)

theorem odd_t5_generic_grid0933 {a m : ℕ} (ha : 7≤a) (hm : 3*(a*a)≤m) :
    GridSpan a (2*m+1) (2*m+a+4) (expected a (2*m+1) (2*m+a+4)) :=
  grid_of_active_gate0338 (by omega) (odd_t5_generic_active_hit0933 ha hm)

#print axioms odd_t5_generic_active_of_rank0933
#print axioms odd_t5_generic_active_hit0933
#print axioms odd_t5_generic_grid0933
end RectangularH3.Backwards107
