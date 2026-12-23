import EarlyGroupedGate0411
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

/-- Old grouped packets are constrained by every occupied source width and
the actual receiver slot. This is a necessary arithmetic inequality, not
a sufficiency claim. -/
theorem old_grouped_packet_budget1059 {a b c r K : ℕ}
    (hc : b<c) (hK : 2*K≤c-b+1) (H : ActiveGroupedGate0411 a b c r) :
    K*(2*(a*b-r)) ≤ K*r+2*(a*r) := by
  obtain ⟨M,n,d,A,hr,hrow,hsizes,hlegal,hM,hct,hfull,hclass,hsize,hslot,hX⟩ := H
  let T (g : Fin a) := c-(M g+M ((finRotate a).symm g))
  let Q (g : Fin a) := ∑ j : Fin n, groupedQuota0411 d A j g
  have hwidth (i : Fin a) : 2*(d i).val+1≤c-b := by
    by_cases hi : M i=0
    · have hh := hclass i
      omega
    · obtain ⟨g,hg⟩ : ∃ g,0<A i g := by
        by_contra! h
        have hz : ∀ g,A i g=0 := fun g => Nat.eq_zero_of_le_zero (h g)
        have hh := hrow i
        simp [hz] at hh
        omega
      have hq : A i g ≤ groupedQuota0411 d A (d i) g := by
        unfold groupedQuota0411
        have h := Finset.single_le_sum
          (f:=fun k : Fin a => if d k = d i then A k g else 0)
          (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
        simpa using h
      have hh := hsize g (d i) (by omega)
      have hh' := hfull g
      omega
  have hTK (g : Fin a) : K≤T g := by
    have hh := hclass ((finRotate a).symm g)
    rw [Equiv.apply_symm_apply] at hh
    have hW := hwidth ((finRotate a).symm g)
    have hF := hfull g
    have hM' := hM g
    have hP := hct g
    dsimp[T]
    omega
  have hQ (g : Fin a) : Q g=∑ i : Fin a, A i g := by
    dsimp [Q,groupedQuota0411]
    rw [Finset.sum_comm]
    simp
  have hQsum : (∑ g,Q g)=r := by
    simp_rw [hQ]
    rw [Finset.sum_comm]
    simpa only [hrow] using hr
  have hBsum : (∑ g : Fin a, (b-M g))=a*b-r := by
    have hr0 : (∑ g : Fin a, ((b-M g)+M g))=a*b := by
      simp only [Nat.sub_add_cancel (hM _), Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    rw [Finset.sum_add_distrib,hr] at hr0
    omega
  have hRow (g : Fin a) : K*(2*(b-M g))≤K*Q g+2*r := by
    have hs (j : Fin n) : 2*(j.val*groupedQuota0411 d A j g)≤T g*groupedQuota0411 d A j g := by
      by_cases hq : 0<groupedQuota0411 d A j g
      · have h := hsize g j hq
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by dsimp[T];omega)
      · have hz : groupedQuota0411 d A j g=0 := by omega
        simp [hz]
    have hSumW := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hs j)
    simp only [←Finset.mul_sum] at hSumW
    change 2*(∑ j : Fin n,j.val*groupedQuota0411 d A j g)≤T g*Q g at hSumW
    have hXX := hX g
    change ((((b-M g)*T g : ℕ):ℤ)-((r-M g-M ((finRotate a).symm g):ℕ):ℤ)) ≤
        ∑ j : Fin n,(j.val*groupedQuota0411 d A j g : ℕ) at hXX
    have hN : (b-M g)*T g≤(∑ j : Fin n,(j.val*groupedQuota0411 d A j g : ℕ))+r := by
      have hh : r-M g-M ((finRotate a).symm g)≤r := by omega
      omega
    have hR : T g*(2*(b-M g))≤T g*Q g+2*r := by
      have hE : T g*(2*(b-M g))=2*((b-M g)*T g) := by ring
      rw [hE]
      omega
    by_cases leq : 2*(b-M g)≤Q g
    · have h := Nat.mul_le_mul_left K leq
      omega
    · let D := 2*(b-M g)-Q g
      have he : D+Q g=2*(b-M g) := by dsimp[D];omega
      have hmul : T g*D + T g*Q g=T g*(2*(b-M g)) := by rw [←Nat.mul_add,he]
      have hlim : T g*D≤2*r := by omega
      have hk := Nat.mul_le_mul_right D (hTK g)
      rw [←he,Nat.mul_add]
      omega
  have hsum := Finset.sum_le_sum (fun g (_ : g ∈ (Finset.univ : Finset (Fin a))) => hRow g)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hBsum,hQsum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
  exact hsum

#print axioms old_grouped_packet_budget1059
end RectangularH3.Backwards107
