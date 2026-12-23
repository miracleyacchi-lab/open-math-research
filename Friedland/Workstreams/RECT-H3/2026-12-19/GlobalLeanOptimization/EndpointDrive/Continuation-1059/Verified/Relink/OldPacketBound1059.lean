import EarlyActiveGate0338
import VariableActiveRank1015
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

theorem old_active_packet_budget1059 {a b c r : ℕ} (H : ActivePermutationGate0338 a b c r) :
    6*r+a ≤ a*(c+2*b) := by
  obtain ⟨M,ρ,hR,hleg,hp,hm,ht,hfull,hs,hslot,hx⟩ := H
  have hfull' (i : Fin a) : b ≤ M i+M (finRotate a i) := by
    have h := hfull (finRotate a i)
    rw [Equiv.symm_apply_apply] at h
    omega
  have hrow (g : Fin a) :
      2*M (ρ.symm g)+2*M (finRotate a (ρ.symm g))+M g+M ((finRotate a).symm g)+1≤c+2*b := by
    have h := hs g
    have hb := hfull' (ρ.symm g)
    unfold activeWidth0338 at h
    omega
  have hsum1 : (∑ g : Fin a, M (ρ.symm g))=r :=
    (Equiv.sum_comp ρ.symm M).trans hR
  have hsum2 : (∑ g : Fin a, M (finRotate a (ρ.symm g)))=r := by
    calc
      _ = ∑ i : Fin a, M (finRotate a i) :=
        Equiv.sum_comp ρ.symm (fun i=>M (finRotate a i))
      _ = ∑ i : Fin a, M i := Equiv.sum_comp (finRotate a) M
      _ = r := hR
  have hsum3 : (∑ g : Fin a, M ((finRotate a).symm g))=r :=
    (Equiv.sum_comp (finRotate a).symm M).trans hR
  have hS : (∑ g : Fin a, (2*M (ρ.symm g)+2*M (finRotate a (ρ.symm g))+
      M g+M ((finRotate a).symm g)+1)) ≤
        (∑ g : Fin a, (c+2*b)) := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset (Fin a))) => hrow g)
  have hB : 2*r+2*r+r+r+a ≤ a*(c+2*b) := by
    rw [Nat.mul_add,show a*(2*b)=2*(a*b) by ring]
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum,hsum1,hsum2,hsum3,hR,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one,Nat.mul_add] using hS
  omega

theorem no_old_active_above_packet_bound1059 {a m p t : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 2*a-6<t)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    ¬activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) := by
  intro h
  have hB := old_active_packet_budget1059 h
  have hr := variable_active_rank1015 ha hp (by omega : 1≤t) hm
  rw [hr] at hB
  have hh : a*(2*p+t)≤4*((a*(2*p+t)+3)/4) := by omega
  have ht' : 2*a<t+6 := by omega
  have hmul := Nat.mul_lt_mul_of_pos_left ht' (by omega : 0<a)
  have hA : a*(2*m+p+a-2+t+2*(2*m+p)) =
      a*(6*m+3*p+a+t-2) := by
    congr 1
    omega
  rw [hA] at hB
  have hA' : a*(6*m+3*p+a+t-2)+2*a=a*(6*m+3*p+a+t) := by
    rw [Nat.mul_comm 2 a,←Nat.mul_add]
    congr 1
    omega
  have hB' : 6*(a*m+(a*(2*p+t)+3)/4)+3*a≤a*(6*m+3*p+a+t) := by omega
  nlinarith only [hB',hh,hmul]

#print axioms old_active_packet_budget1059
#print axioms no_old_active_above_packet_bound1059
end RectangularH3.Backwards107
