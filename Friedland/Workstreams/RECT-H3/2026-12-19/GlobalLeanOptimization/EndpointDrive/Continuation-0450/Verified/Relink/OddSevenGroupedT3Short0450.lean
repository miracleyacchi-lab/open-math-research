import EarlyGroupedGate0411

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat
open RectangularH3.Backwards107

/-- Three common affine allocations, one per rank stratum of the short
third diagonal. Only their arithmetic gate membership is checked. -/
private def M (m : ℕ) (i : Fin 7) : ℕ :=
  if m≤6 then m+(#[1,1,1,1,1,1,1] : Array ℕ)[i.val]! else
  if m≤19 then m+(#[2,1,2,1,1,1,0] : Array ℕ)[i.val]! else
  m+(#[2,1,0,2,1,2,1] : Array ℕ)[i.val]!

private def d (m : ℕ) (i : Fin 7) : Fin 3 :=
  if m≤6 then (#[1,1,1,1,1,1,1] : Array (Fin 3))[i.val]! else
  if m≤19 then (#[2,2,2,1,1,0,1] : Array (Fin 3))[i.val]! else
  (#[2,0,1,2,2,2,2] : Array (Fin 3))[i.val]!

private def alloc0 (m : ℕ) (i g : Fin 7) : ℕ :=
  if i=0 ∧ g=2 then (m-3)+4 else
  if i=1 ∧ g=5 then (m-3)+4 else
  if i=2 ∧ g=4 then (m-3)+4 else
  if i=3 ∧ g=1 then (m-3)+4 else
  if i=4 ∧ g=6 then (m-3)+4 else
  if i=5 ∧ g=0 then (m-3)+4 else
  if i=6 ∧ g=3 then (m-3)+4 else
  0

private def alloc1 (m : ℕ) (i g : Fin 7) : ℕ :=
  if i=0 ∧ g=3 then 5 else
  if i=0 ∧ g=4 then (m-7)+4 else
  if i=1 ∧ g=0 then 5 else
  if i=1 ∧ g=5 then (m-7)+3 else
  if i=2 ∧ g=6 then (m-7)+9 else
  if i=3 ∧ g=0 then (m-7)+3 else
  if i=3 ∧ g=2 then 3 else
  if i=3 ∧ g=6 then 2 else
  if i=4 ∧ g=2 then 2 else
  if i=4 ∧ g=3 then 4 else
  if i=4 ∧ g=6 then (m-7)+2 else
  if i=5 ∧ g=1 then (m-7)+8 else
  if i=6 ∧ g=1 then (m-7)+2 else
  if i=6 ∧ g=2 then 3 else
  if i=6 ∧ g=5 then 2 else
  0

private def alloc2 (m : ℕ) (i g : Fin 7) : ℕ :=
  if i=0 ∧ g=2 then (m-20)+12 else
  if i=0 ∧ g=6 then 10 else
  if i=1 ∧ g=0 then (m-20)+21 else
  if i=2 ∧ g=4 then (m-20)+20 else
  if i=3 ∧ g=1 then (m-20)+7 else
  if i=3 ∧ g=5 then 15 else
  if i=4 ∧ g=0 then (m-20)+21 else
  if i=5 ∧ g=3 then (m-20)+22 else
  if i=6 ∧ g=2 then (m-20)+21 else
  0

private def A (m : ℕ) (i g : Fin 7) : ℕ :=
  if m≤6 then alloc0 m i g else if m≤19 then alloc1 m i g else alloc2 m i g

private theorem cert0 (x : Fin 4) :
    GroupedBudget0411 (2*(3+x.val)+1) (2*(3+x.val)+9)
      (expected 7 (2*(3+x.val)+1) (2*(3+x.val)+9))
      (M (3+x.val)) (d (3+x.val)) (A (3+x.val)) := by
  unfold GroupedBudget0411 groupedQuota0411
  revert x
  decide +kernel

private theorem cert1 (x : Fin 13) :
    GroupedBudget0411 (2*(7+x.val)+1) (2*(7+x.val)+9)
      (expected 7 (2*(7+x.val)+1) (2*(7+x.val)+9))
      (M (7+x.val)) (d (7+x.val)) (A (7+x.val)) := by
  unfold GroupedBudget0411 groupedQuota0411
  revert x
  decide +kernel

private theorem cert2 (x : Fin 7) :
    GroupedBudget0411 (2*(20+x.val)+1) (2*(20+x.val)+9)
      (expected 7 (2*(20+x.val)+1) (2*(20+x.val)+9))
      (M (20+x.val)) (d (20+x.val)) (A (20+x.val)) := by
  unfold GroupedBudget0411 groupedQuota0411
  revert x
  decide +kernel

theorem grouped_hit_odd_seven_t3_short0450 {m : ℕ} (hm : 3≤m) (hu : m≤26) :
    activeGroupedHit0411 7 (2*m+1) (2*m+9) := by
  by_cases h6 : m≤6
  · let x : Fin 4 := ⟨m-3,by omega⟩
    have he : 3+x.val=m := by dsimp [x];omega
    have h := cert0 x
    rw [he] at h
    exact ⟨M m,3,d m,A m,h⟩
  by_cases h19 : m≤19
  · let x : Fin 13 := ⟨m-7,by omega⟩
    have he : 7+x.val=m := by dsimp [x];omega
    have h := cert1 x
    rw [he] at h
    exact ⟨M m,3,d m,A m,h⟩
  let x : Fin 7 := ⟨m-20,by omega⟩
  have he : 20+x.val=m := by dsimp [x];omega
  have h := cert2 x
  rw [he] at h
  exact ⟨M m,3,d m,A m,h⟩

theorem grid_odd_seven_t3_short0450 {m : ℕ} (hm : 3≤m) (hu : m≤26) :
    GridSpan 7 (2*m+1) (2*m+9) (expected 7 (2*m+1) (2*m+9)) :=
  grid_of_active_grouped_gate0411 (by decide) (grouped_hit_odd_seven_t3_short0450 hm hu)

#print axioms grouped_hit_odd_seven_t3_short0450
#print axioms grid_odd_seven_t3_short0450
end RectangularH3.EarlyTransport46
