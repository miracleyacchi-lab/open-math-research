import FiveGapFiveGroupedRoster0812
import Plateau
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

private theorem prev (g : Fin 5) : (finRotate 5).symm g=(![4,0,1,2,3] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel

theorem expected_five_gap_five_even0812 {m : ℕ} (hm : 9≤m) :
    expected 5 (2*m) (2*m+5)=5*m+3 := by
  unfold expected
  rw [show 5+2*m+(2*m+5)-2=4*m+8 by omega]
  apply (ceil_eq_iff (show 0<4*m+8 by omega) (show 0<5*m+3 by omega)).mpr
  rw [show 5*m+3-1=5*m+2 by omega]
  constructor <;> nlinarith only [hm]

theorem gap_five_width0812 {m : ℕ} (hm : 26≤m) (g : Fin 5) (j : Fin 3)
    (h : 0<groupedQuota0411 gapFiveD0812 (gapFiveA0812 m) j g) :
    2*j.val+1≤2*m+5-(gapFiveM0812 m g+gapFiveM0812 m ((finRotate 5).symm g)) := by
  rw [gap_five_tail0812 hm]
  rw [gap_five_quota0812] at h
  fin_cases j <;> fin_cases g <;> simp [gapFiveQ0812,gapFiveT0812] at h ⊢

theorem gap_five_slots0812 {m : ℕ} (hm : 26≤m) (g : Fin 5) :
    (∑ j : Fin 3,(j.val+1)*((groupedQuota0411 gapFiveD0812 (gapFiveA0812 m) j g+
       gapFiveT0812 g-1)/gapFiveT0812 g))≤2*m-gapFiveM0812 m g := by
  simp_rw [gap_five_quota0812]
  fin_cases g <;>
    simp [gapFiveQ0812,gapFiveT0812,gapFiveM0812,Fin.sum_univ_succ] <;> omega

theorem gap_five_delivery0812 {m : ℕ} (hm : 26≤m) (g : Fin 5) :
    ((((2*m-gapFiveM0812 m g)*gapFiveT0812 g: ℕ):ℤ)-
      ((5*m+3-gapFiveM0812 m g-gapFiveM0812 m ((finRotate 5).symm g):ℕ):ℤ)) ≤
      ∑ j : Fin 3,(j.val*groupedQuota0411 gapFiveD0812 (gapFiveA0812 m) j g : ℕ) := by
  rw [prev]
  simp_rw [gap_five_quota0812]
  fin_cases g <;> simp [gapFiveQ0812,gapFiveT0812,gapFiveM0812,Fin.sum_univ_succ] <;> omega

/-- Fixed affine grouped roster for every sufficiently wide even gap-five
configuration; the exact old geometric Gate is supplied, not just mass. -/
theorem five_gap_five_even_grouped0812 {m : ℕ} (hm : 26≤m) :
    activeGroupedHit0411 5 (2*m) (2*m+5) := by
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [expected_five_gap_five_even0812 (by omega)]
  refine ⟨gapFiveM0812 m,3,gapFiveD0812,gapFiveA0812 m,gap_five_total0812 hm,
    gap_five_rows0812 hm,gap_five_packets0812 hm,gap_five_legal0812,
    (fun g=>(gap_five_room0812 hm g).1),(fun g=>(gap_five_room0812 hm g).2.1),
    (fun g=>(gap_five_room0812 hm g).2.2),gap_five_class0812 hm,gap_five_width0812 hm,?_,?_⟩
  · intro g
    dsimp only
    rw [gap_five_tail0812 hm]
    exact gap_five_slots0812 hm g
  · intro g
    dsimp only
    rw [gap_five_tail0812 hm]
    exact gap_five_delivery0812 hm g

#print axioms expected_five_gap_five_even0812
#print axioms gap_five_width0812
#print axioms gap_five_slots0812
#print axioms gap_five_delivery0812
#print axioms five_gap_five_even_grouped0812
end RectangularH3.Backwards107
