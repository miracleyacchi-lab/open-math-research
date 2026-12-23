import FirstDeficitBridge1059
import GeneralS1FullCapacity1059
namespace RectangularH3.Backwards107

/-- At equal axes the available distinct second marks are n rather
than n+1. The rounded quotient satisfies the sharper half bound. -/
theorem first_deficit_full_capacity_nat1059 {q n : ℕ} (hq : 3≤q) (hn : q≤n) :
    let d:=q*(q+1)/(n+q+1)
    q*n≤(q-d)*(n+min n (q+1)) := by
  let d:=q*(q+1)/(n+q+1)
  have hd : d*(n+q+1)≤q*(q+1) := Nat.div_mul_le_self _ _
  have hdlt : d<q := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<n+q+1)).mpr
    have h:=Nat.mul_lt_mul_of_pos_left (show q+1<n+q+1 by omega) (show 0<q by omega)
    simpa [Nat.mul_comm] using h
  change q*n≤(q-d)*(n+min n (q+1))
  by_cases h : q+1≤n
  · rw [min_eq_right h]
    have hsum : (q-d)*(n+q+1)+d*(n+q+1)=q*(n+q+1) := by
      rw [←Nat.add_mul,show q-d+d=q by omega]
    have hprod : q*(n+q+1)=q*n+q*(q+1) := by ring
    rw [show n+(q+1)=n+q+1 by omega]
    omega
  · have hEq : n=q := by omega
    subst n
    rw [min_eq_left (by omega : q≤q+1)]
    have hhalf : 2*d≤q := by
      by_contra h'
      have hbad : q+1≤2*d := by omega
      have hl:=Nat.mul_le_mul_right (q+q+1) hbad
      have hR:=Nat.mul_le_mul_left 2 hd
      rw [Nat.mul_assoc] at hl
      have hstrict : 2*(q*(q+1)) < (q+1)*(q+q+1) := by
        have : (q+1)*(q+q+1)=2*(q*(q+1))+(q+1) := by ring
        omega
      omega
    have hmul := Nat.mul_le_mul_right q (show q≤2*(q-d) by omega)
    have heq : 2*(q-d)*q=(q-d)*(q+q) := by ring
    omega

theorem grid_general_first_excess_all1059 {a b c : ℕ} (hs : Strict a b c)
    (he : deficit a b c=L a b+1) : GridSpan a b c (expected a b c) := by
  obtain ⟨hr,_,hd,_,ht,hk⟩:=first_deficit_exact_rank_top1059 hs he
  let q:=a-1
  let n:=b-1
  let r:=expected a b c
  let d:=q*(q+1)/(b+q)
  have hq:3≤q := by dsimp[q];have :=hs.first;omega
  have hn:q≤n := by dsimp[q,n];have :=hs.ordered₁;omega
  have hqa:q+1=a := by dsimp[q];have :=hs.first;omega
  have hnb:n+1=b := by dsimp[n];have :=hs.first;have :=hs.ordered₁;omega
  change r=q*n at hr
  change d<q at hd
  change smallRankHigh0225 a b r=q*(b-2)+d at ht
  change r-smallRankHigh0225 a b r=q-d at hk
  have hsum : q*(b-2)+q=r := by
    rw [hr,←Nat.mul_succ,show (b-2).succ=n by dsimp[n];have :=hs.first;have :=hs.ordered₁;omega]
  have htop_le : smallRankHigh0225 a b r≤r := by omega
  have hk' : q-d≤q*n := by omega
  have hd' : d=q*(q+1)/(n+q+1) := by unfold d; congr 1;omega
  have hcap:=first_deficit_full_capacity_nat1059 hq hn
  change q*n≤(q-q*(q+1)/(n+q+1))*(n+min n (q+1)) at hcap
  rw [←hd'] at hcap
  have hg:=RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059
    (q:=q) (n:=n) (k:=q-d) (m:=min n (q+1)) hq (by omega)
    (min_le_left _ _) (min_le_right _ _) hk' hcap
  rw [hqa,hnb,←hr,←hk,show r-(r-smallRankHigh0225 a b r)=smallRankHigh0225 a b r by omega] at hg
  have hrange:=strict_rank_range0143 hs
  apply grid_from_rank_top_under_cuts0225 rank_step_recovery_full0225 hs hrange.1 hrange.2 rfl
  intro _ _
  exact hg

def generalFirstExcessAllHit1059 : Scope := fun a b c=>deficit a b c=L a b+1

theorem valid_general_first_excess_all1059 : Valid generalFirstExcessAllHit1059 := by
  intro a b c hs he
  exact grid_general_first_excess_all1059 hs he

#print axioms first_deficit_full_capacity_nat1059
#print axioms grid_general_first_excess_all1059
#print axioms valid_general_first_excess_all1059
end RectangularH3.Backwards107
