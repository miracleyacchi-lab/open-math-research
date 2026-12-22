import EarlyGroupedGate0411

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat
open RectangularH3.Backwards107

/-- Three common affine allocations, one per rank stratum of the short
third diagonal. Only their arithmetic gate membership is checked. -/
private def M (m : ℕ) (i : Fin 7) : ℕ :=
  if m≤5 then m+(#[0,2,1,1,2,1,2] : Array ℕ)[i.val]! else
  if m≤10 then m+(#[1,1,1,2,2,1,2] : Array ℕ)[i.val]! else
  m+(#[1,1,1,1,3,2,2] : Array ℕ)[i.val]!

private def d (m : ℕ) (i : Fin 7) : Fin 5 :=
  if m≤5 then (#[1,2,1,2,2,2,1] : Array (Fin 5))[i.val]! else
  if m≤10 then (#[1,1,2,3,2,2,2] : Array (Fin 5))[i.val]! else
  (#[1,1,1,3,4,3,2] : Array (Fin 5))[i.val]!

private def alloc0 (m : ℕ) (i g : Fin 7) : ℕ :=
  if i=0 ∧ g=4 then (m-4)+2 else
  if i=0 ∧ g=6 then 2 else
  if i=1 ∧ g=0 then (m-4)+6 else
  if i=2 ∧ g=5 then (m-4)+5 else
  if i=3 ∧ g=2 then (m-4)+5 else
  if i=4 ∧ g=0 then (m-4)+3 else
  if i=4 ∧ g=3 then 3 else
  if i=5 ∧ g=3 then (m-4)+5 else
  if i=6 ∧ g=1 then (m-4)+3 else
  if i=6 ∧ g=5 then 3 else
  0

private def alloc1 (m : ℕ) (i g : Fin 7) : ℕ :=
  if i=0 ∧ g=2 then 2 else
  if i=0 ∧ g=3 then 2 else
  if i=0 ∧ g=4 then (m-6)+3 else
  if i=1 ∧ g=0 then (m-6)+7 else
  if i=2 ∧ g=1 then (m-6)+7 else
  if i=3 ∧ g=0 then 4 else
  if i=3 ∧ g=5 then (m-6)+4 else
  if i=4 ∧ g=3 then 4 else
  if i=4 ∧ g=6 then (m-6)+4 else
  if i=5 ∧ g=2 then (m-6)+4 else
  if i=5 ∧ g=3 then 3 else
  if i=6 ∧ g=1 then 5 else
  if i=6 ∧ g=2 then (m-6)+3 else
  0

private def alloc2 (m : ℕ) (i g : Fin 7) : ℕ :=
  if i=0 ∧ g=2 then 5 else
  if i=0 ∧ g=4 then 2 else
  if i=0 ∧ g=6 then (m-11)+5 else
  if i=1 ∧ g=3 then (m-11)+4 else
  if i=1 ∧ g=5 then 8 else
  if i=2 ∧ g=0 then 7 else
  if i=2 ∧ g=5 then 2 else
  if i=2 ∧ g=6 then (m-11)+3 else
  if i=3 ∧ g=1 then (m-11)+12 else
  if i=4 ∧ g=2 then (m-11)+6 else
  if i=4 ∧ g=3 then 8 else
  if i=5 ∧ g=0 then (m-11)+6 else
  if i=5 ∧ g=4 then 7 else
  if i=6 ∧ g=1 then 5 else
  if i=6 ∧ g=2 then 3 else
  if i=6 ∧ g=3 then (m-11)+5 else
  0

private def A (m : ℕ) (i g : Fin 7) : ℕ :=
  if m≤5 then alloc0 m i g else if m≤10 then alloc1 m i g else alloc2 m i g

private theorem cert0 (x : Fin 2) :
    GroupedBudget0411 (2*(4+x.val)+1) (2*(4+x.val)+11)
      (expected 7 (2*(4+x.val)+1) (2*(4+x.val)+11))
      (M (4+x.val)) (d (4+x.val)) (A (4+x.val)) := by
  unfold GroupedBudget0411 groupedQuota0411
  revert x
  decide +kernel

private theorem cert1 (x : Fin 5) :
    GroupedBudget0411 (2*(6+x.val)+1) (2*(6+x.val)+11)
      (expected 7 (2*(6+x.val)+1) (2*(6+x.val)+11))
      (M (6+x.val)) (d (6+x.val)) (A (6+x.val)) := by
  unfold GroupedBudget0411 groupedQuota0411
  revert x
  decide +kernel

private theorem cert2 (x : Fin 12) :
    GroupedBudget0411 (2*(11+x.val)+1) (2*(11+x.val)+11)
      (expected 7 (2*(11+x.val)+1) (2*(11+x.val)+11))
      (M (11+x.val)) (d (11+x.val)) (A (11+x.val)) := by
  unfold GroupedBudget0411 groupedQuota0411
  revert x
  decide +kernel

theorem grouped_hit_odd_seven_t5_short0450 {m : ℕ} (hm : 4≤m) (hu : m≤22) :
    activeGroupedHit0411 7 (2*m+1) (2*m+11) := by
  by_cases h6 : m≤5
  · let x : Fin 2 := ⟨m-4,by omega⟩
    have he : 4+x.val=m := by dsimp [x];omega
    have h := cert0 x
    rw [he] at h
    exact ⟨M m,5,d m,A m,h⟩
  by_cases h19 : m≤10
  · let x : Fin 5 := ⟨m-6,by omega⟩
    have he : 6+x.val=m := by dsimp [x];omega
    have h := cert1 x
    rw [he] at h
    exact ⟨M m,5,d m,A m,h⟩
  let x : Fin 12 := ⟨m-11,by omega⟩
  have he : 11+x.val=m := by dsimp [x];omega
  have h := cert2 x
  rw [he] at h
  exact ⟨M m,5,d m,A m,h⟩

theorem grid_odd_seven_t5_short0450 {m : ℕ} (hm : 4≤m) (hu : m≤22) :
    GridSpan 7 (2*m+1) (2*m+11) (expected 7 (2*m+1) (2*m+11)) :=
  grid_of_active_grouped_gate0411 (by decide) (grouped_hit_odd_seven_t5_short0450 hm hu)

#print axioms grouped_hit_odd_seven_t5_short0450
#print axioms grid_odd_seven_t5_short0450
end RectangularH3.EarlyTransport46
