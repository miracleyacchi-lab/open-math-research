import BinSeats28

/-! Actual middle vectors, marker relations and the localization of
completed derivative rows. -/
namespace RectangularH3.Four.Bins.Shape
noncomputable section
open scoped BigOperators
variable {b k l m D J : ℕ}
variable (H : Shape b k l m D J) (t : Fin m → ℂ) (hi : Function.Injective t)

def middle (i : Fin m) (p : Seat b k l m J) : ℂ := col t i (H.index p)

include hi in
theorem dual (p q : Seat b k l m J) :
    ∑ i, row t (H.index p) i * H.middle t i q = if q=p then 1 else 0 := by
  simp only [middle,row_col t hi,H.index_inj.eq_iff]

include hi in
theorem spans :
    Submodule.span ℂ (Set.range (H.middle t))=⊤ := by
  let L := Submodule.span ℂ (Set.range (H.middle t))
  apply top_unique
  intro y _
  have hs : ∑ p, y p • ∑ i, row t (H.index p) i • H.middle t i = y := by
    funext q
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,H.dual t hi]
    simp
  rw [←hs]
  refine L.sum_mem (fun p _ => L.smul_mem _ (L.sum_mem (fun i _ => L.smul_mem _ ?_)))
  exact Submodule.subset_span ⟨i,rfl⟩

include hi in
theorem zero_rows (j : Fin J) :
    ∑ i, row t (H.marker j) i • H.middle t i = 0 := by
  funext p
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,middle,row_col t hi,
    if_neg (H.avoids p j),Pi.zero_apply]

def length (m l : ℕ) := m/l+3
def slack (k l m j : ℕ) := m/l+2-width k l m j
include H

theorem long_enough (j : Fin J) : length m l≤(H.marker j).val+1 := by
  have h₁ := H.stride j.val j.isLt.le
  have h₂ := lead b l m J j
  have h₃ := H.initial_room.2.1
  rw [mark_value]
  unfold length
  omega

theorem guard (j : Fin J) (x : Fin (initial b l m J)) (hx : x.val+1< initial b l m J)
    (z : ℂ) : pulse (length m l) (H.marker j) (H.index (.inl x)) z=0 := by
  have h₁ := H.stride j.val j.isLt.le
  have h₂ := lead b l m J j
  rw [pulse,index_seed,mark_value,if_neg (by unfold length;omega)]

theorem isolate (j i : Fin J) (hij : i≠j)
    (x : Fin (width k l m i.val)) (z : ℂ) :
    pulse (length m l) (H.marker j) (H.index (.inr ⟨i,x⟩)) z=0 := by
  rw [pulse,if_neg]
  rcases lt_or_gt_of_ne hij with h|h
  · have h₁ := H.after h
    have h₂ := H.before i x
    have h₃ := H.stride j.val j.isLt.le
    rw [mark_value]
    unfold length
    omega
  · have h₁ := H.after h
    rw [index_block]
    omega

theorem signal (j : Fin J) (x : Fin (width k l m j.val)) (z : ℂ) :
    pulse (length m l) (H.marker j) (H.index (.inr ⟨j,x⟩)) z =
      z^slack k l m j.val * z^x.val := by
  have h₁ := H.stride j.val j.isLt.le
  rw [pulse,index_block,mark_value,if_pos (by unfold length;omega),←pow_add]
  congr 1
  unfold length slack
  omega

#print axioms spans
#print axioms zero_rows
#print axioms isolate
#print axioms signal
end
end RectangularH3.Four.Bins.Shape
