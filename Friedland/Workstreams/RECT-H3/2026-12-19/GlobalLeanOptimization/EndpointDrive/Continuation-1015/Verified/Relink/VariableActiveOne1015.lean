import VariableActiveBudget1015
import VariableActiveRank1015
import EvenT5GenericShape0933
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

theorem variable_active_one_hit_of_rank1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hs : 2*p+t=4*s+1)
    (hm : 4*(a*a)≤m)
    (hRank : expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) := by
  let q:=(a+3)/4
  have hq : 1≤q := by dsimp[q];omega
  have hq2 : 2*q+2≤a := by dsimp[q];omega
  have hq4 : a≤4*q := by dsimp[q];omega
  let u (i : Fin a):=s-1+EvenT5.U a q i
  let ρ:=EvenT5.perm a q (by omega)
  have hs1 : 1≤s := by omega
  have hU (i : Fin a) : s≤u i ∧ u i≤s+1 := by
    have h:=EvenT5.u_bounds a q i
    dsimp [u]
    omega
  have hsum : (∑i,u i)=a*s+q := by
    simp only [u,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [EvenT5.u_sum (by omega)]
    change a*(s-1)+(a+q)=a*s+q
    have hz : a*(s-1)+a=a*s := by
      rw [←Nat.mul_succ,show (s-1).succ=s by omega]
    omega
  have hPair (i : Fin a) : u i+u (finRotate a i)≤2*s+1 := by
    have h:=EvenT5.u_pair hq hq2 i
    dsimp [u]
    split_ifs at h <;> omega
  have hPre (g : Fin a) : u g+u ((finRotate a).symm g)≤2*s+1 := by
    have h:=EvenT5.u_prev hq hq2 g
    dsimp [u]
    split_ifs at h <;> omega
  have hPay (g : Fin a) : t≤(u g+u ((finRotate a).symm g)-p)+
      (u (ρ.symm g)+u (finRotate a (ρ.symm g))-p) := by
    have h:=EvenT5.pay hq hq2 hq4 g
    have a1:=EvenT5.u_bounds a q g
    have a2:=EvenT5.u_bounds a q ((finRotate a).symm g)
    have a3:=EvenT5.u_bounds a q (ρ.symm g)
    have a4:=EvenT5.u_bounds a q (finRotate a (ρ.symm g))
    change 5≤EvenT5.U a q g+EvenT5.U a q ((finRotate a).symm g)+
      (EvenT5.U a q (ρ.symm g)+EvenT5.U a q (finRotate a (ρ.symm g))) at h
    dsimp [u]
    omega
  have hR := hRank
  rw [hs,show a*(4*s+1)+3=(a+3)+(a*s)*4 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0<4)] at hR
  have hA : 7*s≤a*s := Nat.mul_le_mul_right s ha
  apply variable_active_of_roster1015 (K:=a*s+q) ha hm hp ht (by omega) u ρ
  · intro i
    have h:=hU i
    omega
  · intro i
    have h:=hPair i
    omega
  · intro g
    have h:=hPre g
    omega
  · exact hsum
  · intro g
    have h:=hPre g
    omega
  · exact EvenT5.legal hq hq2
  · intro g
    have hi:=hPair (ρ.symm g)
    have hg:=hPre g
    omega
  · exact hPay
  · omega

theorem variable_active_one_hit1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hs : 2*p+t=4*s+1)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) :=
  variable_active_one_hit_of_rank1015 ha hp ht ht' hs (by omega)
    (variable_active_rank1015 ha hp (by omega : 1≤t) hm)

theorem variable_active_one_grid1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-12)
    (hs : 2*p+t=4*s+1)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t)) :=
  grid_of_active_gate0338 (by omega) (variable_active_one_hit1015 ha hp ht ht' hs hm)
#print axioms variable_active_one_hit_of_rank1015
#print axioms variable_active_one_hit1015
#print axioms variable_active_one_grid1015
end RectangularH3.Backwards107
