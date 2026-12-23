import BalancedRoster1059
import VariableActiveRank1015
import EvenT5GenericShape0933
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- Constant original owner load in the exact residue 4 | (2p+t).
All widths satisfying this sufficient polynomial budget are genuine
GridSpan witnesses, with neither a finite axis cutoff nor a fixed t. -/
theorem variable_balanced_zero_grid_of_rank1059 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t)
    (hs : 2*p+t=4*s)
    (hm : 4*((a+t)*(a+t))≤m)
    (hRank : expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t)) := by
  let u : Fin a→ℕ := fun _=>s
  let ρ := EvenT5.perm a 1 (by omega)
  have hR := hRank
  have hQ : (a*(2*p+t)+3)/4=a*s := by
    rw [hs,show a*(4*s)+3=3+(a*s)*4 by ring]
    rw [Nat.add_mul_div_right _ _ (by decide : 0<4)]
    omega
  rw [hQ] at hR
  have hsum : (∑i,u i)=a*s := by
    simp only [u,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  have h1 : 1≤s := by omega
  have h2 : 2*s≤a*s := Nat.mul_le_mul_right s (by omega)
  apply variable_balanced_grid_of_roster1059 (K:=a*s) ha hm hp ht u ρ
  · intro i
    dsimp [u]
    omega
  · intro i
    dsimp [u]
    omega
  · intro g
    dsimp [u]
    omega
  · exact hsum
  · intro g
    dsimp [u]
    omega
  · exact EvenT5.legal (q:=1) (by decide) (by omega)
  · intro g
    dsimp [u]
    omega
  · exact hR

theorem variable_balanced_zero_grid1059 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t)
    (hs : 2*p+t=4*s)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m)
    (hm' : 4*((a+t)*(a+t))≤m) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t)) :=
  variable_balanced_zero_grid_of_rank1059 ha hp ht hs hm'
    (variable_active_rank1015 ha hp (by omega : 1≤t) hm)
#print axioms variable_balanced_zero_grid_of_rank1059
#print axioms variable_balanced_zero_grid1059
end RectangularH3.Backwards107
