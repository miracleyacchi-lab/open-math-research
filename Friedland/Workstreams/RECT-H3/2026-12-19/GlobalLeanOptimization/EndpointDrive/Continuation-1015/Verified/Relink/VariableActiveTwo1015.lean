import VariableActiveBudget1015
import VariableActiveRank1015
import EvenT5GenericShape0933
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

private theorem alternating_count1015 (a : ℕ) :
    (∑ i : Fin a, if i.val%2=0 then (1:ℕ) else 0)=(a+1)/2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    split_ifs <;> omega

private theorem next_val_variable_two1015 {a : ℕ} (ha : 2≤a) (i : Fin a) :
    (finRotate a i).val = if i.val+1<a then i.val+1 else 0 := by
  let _ : NeZero a := ⟨by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1<a by omega)]
  split_ifs with hi
  · exact Nat.mod_eq_of_lt hi
  · have hi' := i.isLt
    rw [show i.val+1=a by omega,Nat.mod_self]

theorem variable_active_two_hit_of_rank1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hs : 2*p+t=4*s+2)
    (hm : 4*(a*a)≤m)
    (hRank : expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) := by
  let u (i : Fin a):=s+(if i.val%2=0 then 1 else 0)
  let ρ := EvenT5.perm a 1 (by omega)
  have hs1 : 1≤s := by omega
  have hU (i : Fin a) : s≤u i ∧ u i≤s+1 := by
    dsimp[u]; split_ifs <;> omega
  have hsum : (∑ i,u i)=a*s+(a+1)/2 := by
    simp only [u,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,alternating_count1015]
    rfl
  have hPair (i : Fin a) : 2*s+1≤u i+u (finRotate a i) := by
    have hi:=i.isLt
    dsimp[u]
    rw [next_val_variable_two1015 (by omega)]
    split_ifs <;> omega
  have hPrev (g : Fin a) : 2*s+1≤u g+u ((finRotate a).symm g) := by
    have h:=hPair ((finRotate a).symm g)
    rw [Equiv.apply_symm_apply] at h
    omega
  have hPay (g : Fin a) : t≤(u g+u ((finRotate a).symm g)-p)+
      (u (ρ.symm g)+u (finRotate a (ρ.symm g))-p) := by
    have h:=hPair (ρ.symm g)
    have hn:=hPrev g
    omega
  have hR := hRank
  rw [hs,show a*(4*s+2)+3=(2*a+3)+(a*s)*4 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0<4)] at hR
  have hA : 7*s≤a*s := Nat.mul_le_mul_right s ha
  apply variable_active_of_roster1015 (K:=a*s+(a+1)/2) ha hm hp ht (by omega) u ρ
  · intro i
    have h:=hU i
    omega
  · intro i
    have h1:=hU i
    have h2:=hU (finRotate a i)
    omega
  · intro g
    have h1:=hU g
    have h2:=hU ((finRotate a).symm g)
    omega
  · exact hsum
  · intro g
    have h1:=hU g
    have h2:=hU ((finRotate a).symm g)
    omega
  · exact EvenT5.legal (q:=1) (by decide) (by omega)
  · intro g
    have h1:=hU (ρ.symm g)
    have h2:=hU (finRotate a (ρ.symm g))
    have h3:=hU g
    have h4:=hU ((finRotate a).symm g)
    omega
  · exact hPay
  · omega

theorem variable_active_two_hit1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hs : 2*p+t=4*s+2)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) :=
  variable_active_two_hit_of_rank1015 ha hp ht ht' hs (by omega)
    (variable_active_rank1015 ha hp (by omega : 1≤t) hm)

theorem variable_active_two_grid1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hs : 2*p+t=4*s+2)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t)) :=
  grid_of_active_gate0338 (by omega) (variable_active_two_hit1015 ha hp ht ht' hs hm)
#print axioms variable_active_two_hit_of_rank1015
#print axioms variable_active_two_hit1015
#print axioms variable_active_two_grid1015
end RectangularH3.Backwards107
