import VariableActiveBudget1015
import VariableActiveRank1015
import EvenT5GenericShape0933
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- Constant original owner load in the exact residue 4 | (2p+t).
All widths satisfying this sufficient polynomial budget are genuine
GridSpan witnesses, with neither a finite axis cutoff nor a fixed t. -/
theorem variable_active_zero_hit_of_rank1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-6)
    (hs : 2*p+t=4*s)
    (hm : 4*(a*a)≤m)
    (hRank : expected a (2*m+p) (2*m+p+a-2+t)=a*m+(a*(2*p+t)+3)/4) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) := by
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
  apply variable_active_of_roster1015 (K:=a*s) ha hm hp ht (by omega) u ρ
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
  · intro g
    dsimp [u]
    omega
  · exact hR

theorem variable_active_zero_hit1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-6)
    (hs : 2*p+t=4*s)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) :=
  variable_active_zero_hit_of_rank1015 ha hp ht ht' hs (by omega)
    (variable_active_rank1015 ha hp (by omega : 1≤t) hm)

theorem variable_active_zero_grid1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-6)
    (hs : 2*p+t=4*s)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t)) :=
  grid_of_active_gate0338 (by omega) (variable_active_zero_hit1015 ha hp ht ht' hs hm)

#print axioms variable_active_zero_hit_of_rank1015
#print axioms variable_active_zero_hit1015
#print axioms variable_active_zero_grid1015
end RectangularH3.Backwards107
