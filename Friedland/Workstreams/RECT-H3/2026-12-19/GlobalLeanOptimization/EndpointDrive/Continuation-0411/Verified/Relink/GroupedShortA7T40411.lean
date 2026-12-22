import EarlyGroupedGate0411

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat
open RectangularH3.Backwards107

/-- The short fourth-diagonal intervals use actual labelled allocations.
The 6..12 interval shares one affine owner count and one grouped edge
map with grouped splits; only the three earlier points require distinct allocation tables. -/
private def M (m : ℕ) (i : Fin 7) : ℕ :=
  if m=3 then (#[4,4,4,4,4,4,4] : Array ℕ)[i.val]! else
  if m=4 then (#[5,6,5,5,5,5,5] : Array ℕ)[i.val]! else
  if m=5 then (#[7,6,7,6,6,6,5] : Array ℕ)[i.val]! else
  m+(#[1,2,1,2,1,2,0] : Array ℕ)[i.val]!

private def d (m : ℕ) (i : Fin 7) : Fin 3 :=
  if m=3 then (#[1,1,1,1,1,1,1] : Array (Fin 3))[i.val]! else
  if m=4 then (#[2,2,1,1,1,1,1] : Array (Fin 3))[i.val]! else
  if m=5 then (#[2,2,2,1,1,0,1] : Array (Fin 3))[i.val]! else
  (#[2,2,2,2,2,1,0] : Array (Fin 3))[i.val]!

private def A (m : ℕ) (i g : Fin 7) : ℕ :=
  if m=3 then ((#[#[0,0,0,4,0,0,0],#[0,0,0,0,0,0,4],#[0,0,0,0,4,0,0],#[0,4,0,0,0,0,0],#[0,0,4,0,0,0,0],#[4,0,0,0,0,0,0],#[0,0,0,0,0,4,0]] : Array (Array ℕ))[i.val]!)[g.val]! else
  if m=4 then ((#[#[0,0,0,0,0,0,5],#[0,0,0,3,3,0,0],#[0,0,0,0,0,5,0],#[0,0,5,0,0,0,0],#[5,0,0,0,0,0,0],#[5,0,0,0,0,0,0],#[0,0,0,0,0,5,0]] : Array (Array ℕ))[i.val]!)[g.val]! else
  if m=5 then ((#[#[0,0,0,0,0,0,7],#[0,0,0,0,6,0,0],#[0,0,0,0,0,3,4],#[2,0,0,0,0,4,0],#[0,6,0,0,0,0,0],#[0,0,0,6,0,0,0],#[0,0,0,5,0,0,0]] : Array (Array ℕ))[i.val]!)[g.val]! else
  if i=0 ∧ g=4 then m-3 else
  if i=0 ∧ g=6 then 4 else
  if i=1 ∧ g=0 then m-3 else
  if i=1 ∧ g=6 then 5 else
  if i=2 ∧ g=5 then 3 else
  if i=2 ∧ g=6 then m-2 else
  if i=3 ∧ g=0 then m-1 else
  if i=3 ∧ g=5 then 3 else
  if i=4 ∧ g=1 then 4 else
  if i=4 ∧ g=2 then m-3 else
  if i=5 ∧ g=1 then 3 else
  if i=5 ∧ g=3 then m-1 else
  if i=6 ∧ g=2 then m else 0

private theorem short_budget (x : Fin 10) :
    GroupedBudget0411 (2*(3+x.val)+1) (2*(3+x.val)+10)
       (expected 7 (2*(3+x.val)+1) (2*(3+x.val)+10))
       (M (3+x.val)) (d (3+x.val)) (A (3+x.val)) := by
  unfold GroupedBudget0411 groupedQuota0411
  revert x
  decide +kernel

theorem grouped_hit_odd_t4_a7_short0411 {m : ℕ} (hm : 3≤m) (hu : m≤12) :
    activeGroupedHit0411 7 (2*m+1) (2*m+10) := by
  let x : Fin 10 := ⟨m-3,by omega⟩
  have he : 3+x.val=m := by dsimp [x]; omega
  have hb := short_budget x
  rw [he] at hb
  exact ⟨M m,3,d m,A m,hb⟩

theorem grid_odd_t4_a7_short0411 {m : ℕ} (hm : 3≤m) (hu : m≤12) :
    GridSpan 7 (2*m+1) (2*m+10) (expected 7 (2*m+1) (2*m+10)) :=
  grid_of_active_grouped_gate0411 (by decide) (grouped_hit_odd_t4_a7_short0411 hm hu)

#print axioms grouped_hit_odd_t4_a7_short0411
#print axioms grid_odd_t4_a7_short0411
end RectangularH3.EarlyTransport46
