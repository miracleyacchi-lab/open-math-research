import FlexSeat29

/-! Exact moment localization: the adaptive first width is enough
to remove the guard loss, independent of ratio and divisibility. -/
namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open scoped BigOperators
open Shape (initial)
variable {b k l m D J : ℕ} (S : Order k l m J) (H : Flex b k l m D J)
    (t : Fin m → ℂ) (hi : Function.Injective t)

def middle (i : Fin m) (p : S.Seat b) : ℂ := col t i (S.index H p)

include hi in
theorem dual (p q : S.Seat b) :
    ∑ i, row t (S.index H p) i * S.middle H t i q = if q=p then 1 else 0 := by
  simp only [middle,row_col t hi,(S.index_inj H).eq_iff]

include hi in
theorem spans :
    Submodule.span ℂ (Set.range (S.middle H t))=⊤ := by
  let L := Submodule.span ℂ (Set.range (S.middle H t))
  apply top_unique
  intro y _
  have hs : ∑ p, y p • ∑ i, row t (S.index H p) i • S.middle H t i = y := by
    funext q
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,S.dual H t hi]
    simp
  rw [←hs]
  refine L.sum_mem (fun p _ => L.smul_mem _ (L.sum_mem (fun i _ => L.smul_mem _ ?_)))
  exact Submodule.subset_span ⟨i,rfl⟩

include hi in
theorem zero_rows (j : Fin J) :
    ∑ i, row t (S.marker H j) i • S.middle H t i = 0 := by
  funext p
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,middle,row_col t hi,
    if_neg (S.avoids H p j),Pi.zero_apply]

include H
theorem long_enough (j : Fin J) : S.size+1≤(S.marker H j).val+1 := by
  have h₁ := S.bounds j
  have h₂ := S.lead' b j
  have h₃ := H.initial_room.2.2
  rw [mark_value]
  omega

theorem guard (j : Fin J) (x : Fin (initial b l m J)) (z : ℂ) :
    pulse (S.size+1) (S.marker H j) (S.index H (.inl x)) z=0 := by
  have h₁ := S.bounds j
  rw [pulse,index_seed,mark_value,if_neg]
  unfold first
  by_cases hj : j.val=0
  · have := S.lead j hj
    omega
  · omega

theorem isolate (j i : Fin J) (hij : i≠j)
    (x : Fin (width k l m (S.σ i).val)) (z : ℂ) :
    pulse (S.size+1) (S.marker H j) (S.index H (.inr ⟨i,x⟩)) z=0 := by
  rw [pulse,if_neg]
  rcases lt_or_gt_of_ne hij with h|h
  · have h₁ := S.after H h
    have h₂ := S.before H i x
    have h₃ := S.bounds j
    rw [mark_value]
    omega
  · have h₁ := S.after H h
    rw [index_block]
    omega

theorem signal (j : Fin J) (x : Fin (width k l m (S.σ j).val)) (z : ℂ) :
    pulse (S.size+1) (S.marker H j) (S.index H (.inr ⟨j,x⟩)) z =
      z^(S.size-width k l m (S.σ j).val) * z^x.val := by
  have h₁ := S.bounds j
  rw [pulse,index_block,mark_value,if_pos (by omega),←pow_add]
  congr 1
  omega

#print axioms spans
#print axioms zero_rows
#print axioms guard
#print axioms isolate
#print axioms signal
end
end RectangularH3.Four.Bins.Flex.Order
