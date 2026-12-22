import EarlyGroupedGate0411
import OddT4NotCyclic0338
import GroupedWindow0411

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat
open RectangularH3.Backwards107
/-- Same owner and routing shape for the entire interval. x=m−33. -/
private def M (x : ℕ) (i : Fin 7) : ℕ := x+(#[38,33,35,35,33,37,30] : Array ℕ)[i.val]!
private def d (i : Fin 7) : Fin 5 := (#[4,1,3,1,3,0,1] : Array (Fin 5))[i.val]!
private def A (x : ℕ) (i g : Fin 7) : ℕ :=
  if i=0 ∧ g=6 then x+38
  else if i=1 ∧ g=0 then 5
  else if i=1 ∧ g=3 then x+21
  else if i=1 ∧ g=6 then 7
  else if i=2 ∧ g=0 then x+4
  else if i=2 ∧ g=4 then 31
  else if i=3 ∧ g=2 then 26
  else if i=3 ∧ g=5 then x+9
  else if i=4 ∧ g=0 then 14
  else if i=4 ∧ g=2 then x+19
  else if i=5 ∧ g=2 then x+37
  else if i=6 ∧ g=4 then x+30
  else 0

private theorem grouped_budget (x : Fin 13) :
    GroupedBudget0411 (2*(33+x.val)+1) (2*(33+x.val)+10) (7*(33+x.val)+10)
      (M x.val) d (A x.val) := by
  unfold GroupedBudget0411 groupedQuota0411
  revert x
  decide +kernel

theorem grouped_hit_odd_t4_a7l10_affine33_45_0411 {m : ℕ} (hm : 33≤m) (hu : m≤45) :
    activeGroupedHit0411 7 (2*m+1) (2*m+10) := by
  unfold activeGroupedHit0411 ActiveGroupedGate0411
  rw [odd_t4_a7_rank_ten0338 (by omega) (by omega)]
  let x : Fin 13 := ⟨m-33,by omega⟩
  have he : 33+x.val=m := by dsimp [x]; omega
  have hb := grouped_budget x
  rw [he] at hb
  exact ⟨M x.val,5,d,A x.val,hb⟩

theorem grouped_hit_odd_t4_a7l10_27_45_0411 {m : ℕ} (hm : 27≤m) (hu : m≤45) :
    activeGroupedHit0411 7 (2*m+1) (2*m+10) := by
  by_cases h32:m≤32
  · exact grouped_hit_odd_t4_a7l10_0411 hm h32
  exact grouped_hit_odd_t4_a7l10_affine33_45_0411 (by omega) hu

theorem grid_odd_t4_a7l10_grouped_27_45_0411 {m : ℕ} (hm : 27≤m) (hu : m≤45) :
    GridSpan 7 (2*m+1) (2*m+10) (expected 7 (2*m+1) (2*m+10)) :=
  grid_of_active_grouped_gate0411 (by decide) (grouped_hit_odd_t4_a7l10_27_45_0411 hm hu)

#print axioms grouped_hit_odd_t4_a7l10_affine33_45_0411
#print axioms grouped_hit_odd_t4_a7l10_27_45_0411
#print axioms grid_odd_t4_a7l10_grouped_27_45_0411
end RectangularH3.EarlyTransport46
