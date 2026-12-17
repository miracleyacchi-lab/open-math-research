import CenteredTally137
import CenteredTightInj138
import CenteredTightRaw141

/-! Erase proof and geometry fields before finite evaluation. The equality
with the genuine slot book is checked symbolically once, rather than
reducing the geometric data structure in each scalar certificate. -/
namespace RectangularH3.Centered.Tight
open Bank


theorem val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · simp [List.getElem_range]

theorem labelNat (i : A) (v : Fin (M i)) :
    (block i v).val = CenteredTightRaw.label i.val v.val := rfl

theorem paint (i : A) (x : Fin (M i)) :
    (color (block i x)).val = CenteredTightRaw.paint i.val x.val := by
  unfold color CenteredTightRaw.paint
  rw [block_owner,local_eq]
  have hm : mask i = CenteredTightRaw.mask i.val := rfl
  simp only [hm,apply_ite Fin.val]
  rfl

theorem tint (i : A) (x : Fin (M i)) (j : Fin (depth i)) :
    ((round.packet i).selectedColor x j).val = CenteredTightRaw.tint i.val x.val j.val := by
  let P := round.packet i
  let z : Fin (M i) := P.selected x j
  have pick : z.val = CenteredTightRaw.pick i.val x.val j.val := rfl
  change (P.selectedColor x j).val = _
  simp only [OrderedPacket.selectedColor,apply_ite Fin.val,CenteredTightRaw.tint,←pick]
  have hmin : min (block i x) (block i z) = block i (min x z) := by
    rcases le_total x z with hd | hd
    · have hu : block i x ≤ block i z := by
        rcases hd.eq_or_lt with e | e
        · exact (congrArg (block i) e).le
        exact (round.roster.ordered i _ _ e).le
      rw [min_eq_left hu,min_eq_left hd]
    have hu : block i z ≤ block i x := by
      rcases hd.eq_or_lt with e | e
      · exact (congrArg (block i) e).le
      exact (round.roster.ordered i _ _ e).le
    rw [min_eq_right hu,min_eq_right hd]
  change (if x.val < coreLen i then (color (min (block i x) (block i z))).val
      else if z.val < coreLen i then (color (block i x)).val
      else (color (block i z)).val) = _
  rw [hmin,paint,paint,paint]
  rfl

theorem idx_value (g : A) (j : Fin (bank g).depth) :
    ((bank g).idx j.succ).val = CenteredTightRaw.idx g.val j.val := rfl

theorem addr (g : A) (j : Fin (bank g).depth) (v : Fin (round.roster.n ((bank g).idx j.succ))) :
    (slot g j v).map Fin.val =
      CenteredTightRaw.addr g.val (CenteredTightRaw.idx g.val j.val) v.val := by
  have he : raw g j v = CenteredTightRaw.seat g.val (CenteredTightRaw.idx g.val j.val) v.val := rfl
  have he' : (bank g).e = CenteredTightRaw.slots g.val := rfl
  unfold slot CenteredTightRaw.addr
  split
  · rename_i h
    rw [if_pos (show _ from he ▸ he' ▸ h)]
    rfl
  rename_i h
  rw [if_neg (show _ from he ▸ he' ▸ h)]
  rfl

theorem weight (g : A) (j : Fin (bank g).depth) (v : Fin (round.roster.n ((bank g).idx j.succ))) :
    ((book g).labelRows j v).length = CenteredTightRaw.weight g.val j.val v.val := by
  let i := (bank g).idx j.succ
  let L := (List.finRange (depth i)).filter
    (fun (k : Fin (depth i)) => decide ((round.packet i).selectedColor v k = g))
  have hi : i.val = CenteredTightRaw.idx g.val j.val := rfl
  have left : ((book g).labelRows j v).length = if j.val < 2 then L.length+1 else 1 := by
    unfold Bank.SlotMap.labelRows Bank.SlotMap.derivative
    simp only [List.length_cons,List.length_map,book,opening,decide_eq_true_eq]
    split <;> rfl
  rw [left,CenteredTightRaw.weight]
  by_cases h : j.val < 2
  · rw [if_pos h,if_pos h,Nat.add_comm 1,←hi]
    apply congrArg Nat.succ
    change L.length = ((List.range (depth i)).filter _).length
    unfold L
    rw [← val_finRange,List.filter_map,List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro k _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Function.comp_apply,beq_iff_eq]
    rw [Fin.ext_iff]
    exact (congrArg (fun n : ℕ => n = g.val) (tint i v k)).to_iff
  simp only [h,if_false]

theorem effects (g : A) : (book g).effects = CenteredTightRaw.effects g.val := by
  unfold Bank.SlotMap.effects CenteredTightRaw.effects
  rw [←val_finRange,List.flatMap_map]
  apply congrArg (fun f => (List.finRange (bank g).depth).flatMap f)
  funext j
  have eq : CenteredTightRaw.M (CenteredTightRaw.idx g.val j.val) =
      round.roster.n ((bank g).idx j.succ) := rfl
  change _ = (List.range (CenteredTightRaw.M (CenteredTightRaw.idx g.val j.val))).map _
  rw [eq,←val_finRange,List.map_map]
  apply List.map_congr_left
  intro v _
  exact Prod.ext (addr g j v) (weight g j v)

theorem tally_eq (e : ℕ) (xs : List (Option ℕ × ℕ)) :
    CenteredTightRaw.tally e xs = Bank.SlotMap.tally e xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨z,w⟩
    cases z <;> simp [CenteredTightRaw.tally,Bank.SlotMap.tally,ih]

theorem check_eq (g : A) : (book g).receipt = CenteredTightRaw.receipt g.val := by
  unfold SlotMap.receipt CenteredTightRaw.receipt
  rw [effects,tally_eq]
  rfl

#print axioms check_eq
end RectangularH3.Centered.Tight
