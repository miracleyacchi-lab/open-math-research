import FAV24ReceiverPackingDataV102039

open scoped BigOperators
namespace RectangularH3.FA2039S
namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

/-- Closed original 7.34 slot arithmetic for the B-destination. It
counts the selected original incidence bits, not pairwise rank. -/
def groupSendB (h : D.Group) (u : Fin (D.groupSize h)) : ℕ :=
  let i := h.1
  let j := h.2
  if u.val<(D.partitions i).k j then
    FAHall2039.slot34 (D.d i) (D.d i) 0 (D.bits i j) u.val
  else FAHall2039.slot34 (D.d i) ((D.partitions i).q j) (D.d i)
    (D.bits i j) (u.val-(D.partitions i).k j)

/-- Destination choices transported to the exact original physical
packet position; only UInt bit incidence is relevant to the count. -/
theorem destAtMark (i : Fin a) (j : Fin (D.ng i))
    (u : Fin ((D.partitions i).k j+(D.partitions i).q j))
    (w : Fin (D.d (D.owner (D.groupMark i j u)))) :
    D.dest ⟨D.groupMark i j u,w⟩=
      if (D.bits i j).testBit (if u.val<(D.partitions i).k j then min w.val u.val
        else D.d i+min w.val (u.val-(D.partitions i).k j))
      then D.sendB i j else D.sendA i j := by
  change (if (D.bits (D.group (D.groupMark i j u)).1
    (D.group (D.groupMark i j u)).2).testBit
    (if (D.localPos (D.groupMark i j u)).val<D.localK (D.groupMark i j u) then
      min w.val (D.localPos (D.groupMark i j u)).val
    else D.d (D.owner (D.groupMark i j u))+
      min w.val ((D.localPos (D.groupMark i j u)).val-D.localK (D.groupMark i j u)))
    then D.sendB (D.group (D.groupMark i j u)).1 (D.group (D.groupMark i j u)).2
    else D.sendA (D.group (D.groupMark i j u)).1 (D.group (D.groupMark i j u)).2)=_
  have ho : D.owner (D.groupMark i j u)=i := D.owner_mark i _
  rw [D.localPos_mark_val,D.localK_mark,D.group_mark]
  let read (v : Fin a) : Fin a :=
    if (D.bits i j).testBit (if u.val<(D.partitions i).k j then min w.val u.val
        else D.d v+min w.val (u.val-(D.partitions i).k j))
      then D.sendB i j else D.sendA i j
  change read (D.owner (D.groupMark i j u))=read i
  exact congrArg read ho

/-- Counting destinations when both destinations may coincide.
The two bit classes partition the actual selected arm set. -/
theorem bitDestCount2039 (d : ℕ) (f : ℕ→Bool) (x y g : Fin a) :
    (∑w∈Finset.range d,if (if f w then y else x)=g then 1 else 0)=
      (if x=g then d-(∑w∈Finset.range d,if f w then 1 else 0) else 0)+
      (if y=g then (∑w∈Finset.range d,if f w then 1 else 0) else 0) := by
  classical
  have mass : (∑w∈Finset.range d,if f w then 0 else 1)+
      (∑w∈Finset.range d,if f w then 1 else 0)=d := by
    rw [←Finset.sum_add_distrib]
    have h : (fun w:ℕ=>(if f w then (0:ℕ) else 1)+(if f w then 1 else 0))=(fun _=>1) := by
      funext w
      split <;> simp_all
    rw [h]
    simp
  have eq : (fun w:ℕ=>if (if f w then y else x)=g then (1:ℕ) else 0)=
      fun w=>(if x=g then (if f w then 0 else 1) else 0)+
        (if y=g then (if f w then 1 else 0) else 0) := by
    funext w
    by_cases hb:f w=true <;> by_cases hx:x=g <;> by_cases hy:y=g <;> simp_all
  have hsub : (∑w∈Finset.range d,if f w then 0 else 1)=
      d-(∑w∈Finset.range d,if f w then 1 else 0) := by omega
  rw [eq,Finset.sum_add_distrib]
  by_cases hx:x=g <;> by_cases hy:y=g <;>
    simp only [hx,hy,if_true,if_false,Finset.sum_const_zero,zero_add,add_zero,hsub]

theorem groupArmFormula (g : Fin a) (h : D.Group) (u : Fin (D.groupSize h)) :
    D.groupArms g h u=
      (if D.sendA h.1 h.2=g then D.d h.1-D.groupSendB h u else 0)+
      (if D.sendB h.1 h.2=g then D.groupSendB h u else 0) := by
  classical
  rcases h with ⟨i,j⟩
  change Fin ((D.partitions i).k j+(D.partitions i).q j) at u
  let f (w : ℕ) : Bool := (D.bits i j).testBit
    (if u.val<(D.partitions i).k j then min w u.val
      else D.d i+min w (u.val-(D.partitions i).k j))
  have ho : D.owner (D.groupMark i j u)=i := D.owner_mark i _
  have cnt : D.groupArms g ⟨i,j⟩ u=
      ∑w∈Finset.range (D.d i),if (if f w then D.sendB i j else D.sendA i j)=g then 1 else 0 := by
    unfold groupArms
    rw [Fintype.card_subtype,Finset.card_filter]
    change (∑w:Fin (D.d (D.owner (D.groupMark i j u))),
      if D.dest ⟨D.groupMark i j u,w⟩=g then (1:ℕ) else 0)=_
    calc
      _ = ∑w:Fin (D.d (D.owner (D.groupMark i j u))),
          if (if f w.val then D.sendB i j else D.sendA i j)=g then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        exact congrArg (fun x:Fin a=>if x=g then (1:ℕ) else 0) (D.destAtMark i j u w)
      _ = _ := by
        let read (w : ℕ) : ℕ := if (if f w then D.sendB i j else D.sendA i j)=g then 1 else 0
        change (∑w:Fin (D.d (D.owner (D.groupMark i j u))),read w.val)=
          ∑w∈Finset.range (D.d i),read w
        exact (Fin.sum_univ_eq_sum_range read (D.d (D.owner (D.groupMark i j u)))).trans
          (congrArg (fun n:ℕ=>∑w∈Finset.range n,read w) (congrArg D.d ho))
  have bcnt : (∑w∈Finset.range (D.d i),if f w then 1 else 0)=D.groupSendB ⟨i,j⟩ u := by
    unfold f groupSendB
    dsimp only
    by_cases h:u.val<(D.partitions i).k j
    · simp only [if_pos h]
      exact actual_main_slot34_2039 _ _ _
    · simp only [if_neg h]
      apply actual_tail_slot34_2039
      · exact (D.partitions i).tailFit j
      · have hu := u.isLt
        change u.val<(D.partitions i).k j+(D.partitions i).q j at hu
        omega
  rw [cnt,bitDestCount2039,bcnt]

end
end OwnerSystem2039
#print axioms OwnerSystem2039.groupArmFormula
end RectangularH3.FA2039S
