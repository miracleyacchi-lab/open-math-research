import VariableActiveBudget1015
import VariableActiveRank1015
import EvenT5GenericShape0933
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

private theorem next_val_variable_three1015 {a : ℕ} (ha : 2≤a) (i : Fin a) :
    (finRotate a i).val = if i.val+1<a then i.val+1 else 0 := by
  let _ : NeZero a := ⟨by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<a by omega)]
  split_ifs with hi
  · exact Nat.mod_eq_of_lt hi
  · have hi' := i.isLt
    rw [show i.val+1=a by omega,Nat.mod_self]

theorem variable_active_three_hit_of_rank1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hs : 2*p+t=4*s+3)
    (hm : 4*(a*a)≤m)
    (hRank : expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) := by
  let q:=a/4
  have hq : 1≤q := by dsimp [q]; omega
  have hq2 : 2*q+2≤a := by dsimp [q]; omega
  have hq4 : 4*q≤a := by dsimp [q]; omega
  have hs1 : 1≤s := by omega
  let u (i : Fin a):=s+2-EvenT5.U a q i
  let ρ := (EvenT5.perm a (q-1) (by omega)).symm
  have hU (i : Fin a) : s≤u i ∧ u i≤s+1 := by
    have h:=EvenT5.u_bounds a q i
    dsimp [u]
    omega
  have hsum : (∑ i,u i)=a*(s+1)-q := by
    have hv (i : Fin a) : u i+EvenT5.U a q i=s+2 := by
      have h:=EvenT5.u_bounds a q i
      dsimp [u]
      omega
    have hsum' : (∑ i,(u i+EvenT5.U a q i))=a*(s+2) := by
      simp only [hv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rfl
    rw [Finset.sum_add_distrib,EvenT5.u_sum (by omega),Nat.mul_add] at hsum'
    have h : a*(s+1)=a*s+a := by ring
    omega
  have hDp (i : Fin a) : u i+u (finRotate a i)-p=
      2*s+4-p-(EvenT5.U a q i+EvenT5.U a q (finRotate a i)) := by
    have h1:=EvenT5.u_bounds a q i
    have h2:=EvenT5.u_bounds a q (finRotate a i)
    dsimp [u]
    omega
  have hPp (g : Fin a) : u g+u ((finRotate a).symm g)-p=
      2*s+4-p-(EvenT5.U a q g+EvenT5.U a q ((finRotate a).symm g)) := by
    have h1:=EvenT5.u_bounds a q g
    have h2:=EvenT5.u_bounds a q ((finRotate a).symm g)
    dsimp [u]
    omega
  have hD (i : Fin a) : 2*(u i+u (finRotate a i)-p)≤t+2 := by
    rw [hDp,EvenT5.u_pair hq hq2]
    split_ifs <;> omega
  have hPrev (g : Fin a) : 2*(u g+u ((finRotate a).symm g)-p)≤t+2 := by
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
      rw [next_val_variable_three1015 (by omega),hv] at h
      split_ifs at h <;> omega
  have hPay (g : Fin a) : t≤(u g+u ((finRotate a).symm g)-p)+
      (u (ρ.symm g)+u (finRotate a (ρ.symm g))-p) := by
    let i := ρ.symm g
    change t≤(u g+u ((finRotate a).symm g)-p)+(u i+u (finRotate a i)-p)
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
      omega
    · rw [if_neg hg]
      split_ifs <;> omega
  have hR := hRank
  rw [hs,show a*(4*s+3)+3=(3*a+3)+(a*s)*4 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0<4)] at hR
  have hK' : a*(s+1)=a*s+a := by ring
  have hA : 7*s≤a*s := Nat.mul_le_mul_right s ha
  apply variable_active_of_roster1015 (K:=a*(s+1)-q) ha hm hp ht (by omega) u ρ
  · intro i
    have h:=hU i
    omega
  · exact hD
  · exact hPrev
  · exact hsum
  · intro g
    have h1:=hU g
    have h2:=hU ((finRotate a).symm g)
    omega
  · exact hLeg
  · intro g
    have h1:=hD (ρ.symm g)
    have h2:=hPrev g
    omega
  · exact hPay
  · omega

theorem variable_active_three_hit1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hs : 2*p+t=4*s+3)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) :=
  variable_active_three_hit_of_rank1015 ha hp ht ht' hs (by omega)
    (variable_active_rank1015 ha hp (by omega : 1≤t) hm)

theorem variable_active_three_grid1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hs : 2*p+t=4*s+3)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t)) :=
  grid_of_active_gate0338 (by omega) (variable_active_three_hit1015 ha hp ht ht' hs hm)
#print axioms variable_active_three_hit_of_rank1015
#print axioms variable_active_three_hit1015
#print axioms variable_active_three_grid1015
end RectangularH3.Backwards107
