import FiveGapFiveGroupedRoster0853
import FiveGapFiveGroupedBudget0812
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

private theorem prev (g : Fin 5) : (finRotate 5).symm g=(![4,0,1,2,3] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel

theorem gap_five_width0933 {m : ℕ} (hm : 14≤m) (g : Fin 5) (j : Fin 3)
    (h : 0<groupedQuota0411 gapFiveD0853 (gapFiveA0853 m) j g) :
    2*j.val+1≤2*m+5-(gapFiveM0853 m g+gapFiveM0853 m ((finRotate 5).symm g)) := by
  rw [gap_five_tail0853 hm]
  rw [gap_five_quota0853] at h
  fin_cases j <;> fin_cases g <;> simp [gapFiveQ0853,gapFiveT0853] at h ⊢

theorem gap_five_slots0933 {m : ℕ} (hm : 14≤m)
    (hBudget : 3*(m+1)≤5*((m+1)/3+(m-1)/3)) (g : Fin 5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 gapFiveD0853 (gapFiveA0853 m) j g+
       gapFiveT0853 g-1)/gapFiveT0853 g))≤2*m-gapFiveM0853 m g := by
  have hn : 5*((m-1)/3)≤2*(m+1) := by omega
  have hQ : m+1+gapFiveSplit0853 m≤5*((m+1)/3) := by
    unfold gapFiveSplit0853
    omega
  have hLt : (m+1+gapFiveSplit0853 m+4)/5<(m+1)/3+1 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<5)).mpr
    omega
  have hBound : 3*((m+1+gapFiveSplit0853 m+4)/5)≤m+1 := by
    calc
      _ ≤ 3*((m+1)/3) := Nat.mul_le_mul_left 3 (Nat.le_of_lt_succ hLt)
      _ ≤ _ := by omega
  unfold gapFiveSplit0853 at hBound
  simp_rw [gap_five_quota0853]
  fin_cases g <;>
    simp [gapFiveQ0853,gapFiveT0853,gapFiveM0853,gapFiveSplit0853,Fin.sum_univ_succ] <;> omega

theorem gap_five_delivery0933 {m : ℕ} (hm : 14≤m) (g : Fin 5) :
    ((((2*m-gapFiveM0853 m g)*gapFiveT0853 g: ℕ):ℤ)-
      ((5*m+3-gapFiveM0853 m g-gapFiveM0853 m ((finRotate 5).symm g):ℕ):ℤ)) ≤
      ∑ j : Fin 3,(j.val*groupedQuota0411 gapFiveD0853 (gapFiveA0853 m) j g : ℕ) := by
  rw [prev]
  simp_rw [gap_five_quota0853]
  fin_cases g <;> simp [gapFiveQ0853,gapFiveT0853,gapFiveM0853,gapFiveSplit0853,Fin.sum_univ_succ] <;> omega

/-- Fixed affine grouped roster for every sufficiently wide even gap-five
configuration; the exact old geometric Gate is supplied, not just mass. -/
theorem five_gap_five_even_grouped0933 {m : ℕ} (hm : 14≤m)
    (hBudget : 3*(m+1)≤5*((m+1)/3+(m-1)/3)) :
    activeGroupedHit0411 5 (2*m) (2*m+5) := by
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [expected_five_gap_five_even0812 (by omega)]
  refine ⟨gapFiveM0853 m,3,gapFiveD0853,gapFiveA0853 m,gap_five_total0853 hm,
    gap_five_rows0853 hm,gap_five_packets0853 hm,gap_five_legal0853,
    (fun g=>(gap_five_room0853 hm g).1),(fun g=>(gap_five_room0853 hm g).2.1),
    (fun g=>(gap_five_room0853 hm g).2.2),gap_five_class0853 hm,gap_five_width0933 hm,?_,?_⟩
  · intro g
    dsimp only
    rw [gap_five_tail0853 hm]
    exact gap_five_slots0933 hm hBudget g
  · intro g
    dsimp only
    rw [gap_five_tail0853 hm]
    exact gap_five_delivery0933 hm g

#print axioms gap_five_width0933
#print axioms gap_five_slots0933
#print axioms gap_five_delivery0933
#print axioms five_gap_five_even_grouped0933
end RectangularH3.Backwards107
