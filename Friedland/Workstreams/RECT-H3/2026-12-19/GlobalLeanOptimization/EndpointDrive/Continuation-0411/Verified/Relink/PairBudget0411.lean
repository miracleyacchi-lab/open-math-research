import EarlyGroupedGate0411
import EarlyActiveGate0338
import CyclicShiftNativeGate0338
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

theorem pair_full_rank_lower0411 {a b r : ℕ} (M : Fin a→ℕ)
    (hR : (∑ i,M i)=r)
    (hfull : ∀ g,b≤M g+M ((finRotate a).symm g)) : a*b≤2*r := by
  have hprev : (∑ i : Fin a,M ((finRotate a).symm i))=r :=
    (Equiv.sum_comp (finRotate a).symm M).trans hR
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ:Finset (Fin a)))=>hfull i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    Finset.sum_add_distrib,hR,hprev,two_mul] using hh

theorem grouped_under_half_not_hit0411 {a b c : ℕ} (hlo : 2*expected a b c<a*b) :
    ¬activeGroupedHit0411 a b c := by
  rintro ⟨M,n,d,A,hR,hrow,hsize,hleg,hM,hct,hfull,hrest⟩
  exact (not_le_of_gt hlo) (pair_full_rank_lower0411 M hR hfull)

theorem active_under_half_not_hit0411 {a b c : ℕ} (hlo : 2*expected a b c<a*b) :
    ¬activePermutationHit0338 a b c := by
  rintro ⟨M,ρ,hR,hleg,hp,hm,ht,hfull,hrest⟩
  exact (not_le_of_gt hlo) (pair_full_rank_lower0411 M hR hfull)

theorem cyclic_under_half_not_hit0411 {a b c : ℕ} (hlo : 2*expected a b c<a*b) :
    ¬cyclicShiftNativeHit0338 a b c := by
  rintro ⟨M,H⟩
  exact (not_le_of_gt hlo) (pair_full_rank_lower0411 M H.total H.full)

/-- The c=b+1 slice when a>2 has no slack for these pair-full routes:
all adjacent sums must be b. -/
theorem pair_full_rank_at_bottom0411 {a b r : ℕ} (M : Fin a→ℕ)
    (hR : (∑ i,M i)=r)
    (hfull : ∀ g,b≤M g+M ((finRotate a).symm g))
    (hct : ∀ g,M g+M ((finRotate a).symm g)<b+1) :
    a*b=2*r := by
  have hprev : (∑ i : Fin a,M ((finRotate a).symm i))=r :=
    (Equiv.sum_comp (finRotate a).symm M).trans hR
  have hh : (∑ g : Fin a,b) = ∑ g : Fin a,(M g+M ((finRotate a).symm g)) := by
    apply Finset.sum_congr rfl
    intro i _
    have h1 := hct i
    have h2 := hfull i
    omega
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    Finset.sum_add_distrib,hR,hprev,two_mul] using hh

#print axioms pair_full_rank_lower0411
#print axioms grouped_under_half_not_hit0411
#print axioms active_under_half_not_hit0411
#print axioms cyclic_under_half_not_hit0411
#print axioms pair_full_rank_at_bottom0411
end RectangularH3.Backwards107
