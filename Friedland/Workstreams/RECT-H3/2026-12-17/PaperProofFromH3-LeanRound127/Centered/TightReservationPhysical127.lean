import CenteredTightBase134
import CenteredBudget149
import TightReservationRaw127

/-! The initial physical book at (25,25,89), with no placement of free
ordinary donor labels. Every tag and derivative is checked against the
two raw reserved packets and the actual cyclic Round. -/
namespace RectangularH3.Centered.Tight.Reservation
open Packet Bank
noncomputable section


theorem val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · simp [List.getElem_range]

theorem paint (i : A) (x : Fin (M i)) :
    (color (block i x)).val = CenteredTightReservedRaw.paint i.val x.val := by
  unfold color CenteredTightReservedRaw.paint
  rw [block_owner,local_eq]
  have hm : mask i = CenteredTightReservedRaw.mask i.val := rfl
  simp only [hm,apply_ite Fin.val]
  rfl

theorem tint (i : A) (x : Fin (M i)) (j : Fin (depth i)) :
    ((round.packet i).selectedColor x j).val = CenteredTightReservedRaw.tint i.val x.val j.val := by
  let P := round.packet i
  let z : Fin (M i) := P.selected x j
  have pick : z.val = CenteredTightReservedRaw.pick i.val x.val j.val := rfl
  change (P.selectedColor x j).val = _
  simp only [OrderedPacket.selectedColor,apply_ite Fin.val,CenteredTightReservedRaw.tint,←pick]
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

abbrev J (g : A) := Fin (bank g).depth
abbrev V (g : A) (j : J g) := Fin (round.roster.n ((bank g).idx j.succ))
abbrev S (g : A) := Fin (bank g).e

def active {g : A} (j : J g) : Bool := decide (j.val < 2)

theorem packet_guard (g : A) (j : J g)
    (h : CenteredTightReservedRaw.valid g.val = true) (hj : j.val < 2) :
    CenteredTightReservedRaw.packetValid g.val j.val = true := by
  simp only [CenteredTightReservedRaw.valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₀,h₁⟩,_⟩,_⟩ := h
  have jval : j.val = 0 ∨ j.val = 1 := by omega
  rcases jval with z | z
  · simpa only [z] using h₀
  · simpa only [z] using h₁

theorem seat_bound (g : A) (j : J g) (v : V g j)
    (h : CenteredTightReservedRaw.valid g.val = true) (hj : j.val < 2) :
    0 < CenteredTightReservedRaw.seat g.val j.val v.val ∧
      CenteredTightReservedRaw.seat g.val j.val v.val ≤ (bank g).e := by
  have ht := packet_guard g j h hj
  simp only [CenteredTightReservedRaw.packetValid, Bool.and_eq_true] at ht
  apply of_decide_eq_true
  apply (List.all_eq_true.mp ht.2)
  apply List.mem_map.mpr
  refine ⟨v.val,List.mem_range.mpr ?_,rfl⟩
  exact v.isLt

theorem seat_inj (g : A) (j : J g)
    (h : CenteredTightReservedRaw.valid g.val = true) (hj : j.val < 2) :
    Function.Injective (fun v : V g j => CenteredTightReservedRaw.seat g.val j.val v.val) := by
  have ht := packet_guard g j h hj
  simp only [CenteredTightReservedRaw.packetValid, Bool.and_eq_true] at ht
  have hn : (CenteredTightReservedRaw.packetSeats g.val j.val).Nodup := of_decide_eq_true ht.1
  change ((List.range (round.roster.n ((bank g).idx j.succ))).map
    (CenteredTightReservedRaw.seat g.val j.val)).Nodup at hn
  rw [←val_finRange,List.map_map] at hn
  rw [←List.nodup_ofFn,List.ofFn_eq_map]
  exact hn

def tag (g : A) (j : J g) (v : V g j)
    (h : CenteredTightReservedRaw.valid g.val = true) : Option (S g) :=
  if hj : j.val < 2 then
    some ⟨CenteredTightReservedRaw.seat g.val j.val v.val - 1, by
      have hv := (seat_bound g j v h hj).2
      have hp := (seat_bound g j v h hj).1
      omega⟩
  else none

theorem addr (g : A) (j : J g) (v : V g j)
    (h : CenteredTightReservedRaw.valid g.val = true) :
    (tag g j v h).map Fin.val = CenteredTightReservedRaw.addr g.val j.val v.val := by
  by_cases hj : j.val < 2
  · simp [tag,CenteredTightReservedRaw.addr,hj]
  · simp [tag,CenteredTightReservedRaw.addr,hj]

def book (g : A) (h : CenteredTightReservedRaw.valid g.val = true) : SlotMap (bank g) where
  slot j v := tag g j v h
  active := active
  only := by
    intro j ha u v k hu hv
    have hj : j.val < 2 := of_decide_eq_true ha
    change tag g j u h = some k at hu
    change tag g j v h = some k at hv
    have hraw : CenteredTightReservedRaw.addr g.val j.val u.val =
        CenteredTightReservedRaw.addr g.val j.val v.val := by
      rw [←addr g j u h,←addr g j v h,hu,hv]
    simp only [CenteredTightReservedRaw.addr,hj,if_true,Option.some.injEq] at hraw
    apply seat_inj g j h hj
    change CenteredTightReservedRaw.seat g.val j.val u.val = CenteredTightReservedRaw.seat g.val j.val v.val
    have hbu := (seat_bound g j u h hj).1
    have hbv := (seat_bound g j v h hj).1
    omega

theorem empty (g : A) (h : CenteredTightReservedRaw.valid g.val = true) :
    (book g h).EmptyFree := by
  intro j hj v
  change decide (j.val < 2) = false at hj
  change tag g j v h = none
  simp [tag, of_decide_eq_false hj]

theorem full (g : A) (h : CenteredTightReservedRaw.valid g.val = true) :
    (book g h).AllReserved := by
  intro j hj v
  change decide (j.val < 2) = true at hj
  change ∃ k, tag g j v h = some k
  unfold tag
  simp only [dif_pos (of_decide_eq_true hj)]
  exact ⟨_,rfl⟩

theorem weight (g : A) (j : J g) (v : V g j)
    (h : CenteredTightReservedRaw.valid g.val = true) :
    ((book g h).labelRows j v).length = CenteredTightReservedRaw.weight g.val j.val v.val := by
  let i := (bank g).idx j.succ
  let L := (List.finRange (depth i)).filter
    (fun (k : Fin (depth i)) => decide ((round.packet i).selectedColor v k = g))
  have hi : i.val = CenteredTightReservedRaw.idx g.val j.val := rfl
  have left : ((book g h).labelRows j v).length = if j.val < 2 then L.length+1 else 1 := by
    unfold Bank.SlotMap.labelRows Bank.SlotMap.derivative
    simp only [List.length_cons,List.length_map,book,active,decide_eq_true_eq]
    split <;> rfl
  rw [left,CenteredTightReservedRaw.weight]
  by_cases hj : j.val < 2
  · rw [if_pos hj,if_pos hj,Nat.add_comm 1,←hi]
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
  simp only [hj,if_false]

theorem effects (g : A) (h : CenteredTightReservedRaw.valid g.val = true) :
    (book g h).effects = CenteredTightReservedRaw.effects g.val := by
  unfold Bank.SlotMap.effects CenteredTightReservedRaw.effects CenteredTightReservedRaw.localEffects
  rw [←val_finRange,List.flatMap_map]
  apply congrArg (fun f => (List.finRange (bank g).depth).flatMap f)
  funext j
  have eq : CenteredTightReservedRaw.M (CenteredTightReservedRaw.idx g.val j.val) =
      round.roster.n ((bank g).idx j.succ) := rfl
  change _ = (List.range (CenteredTightReservedRaw.M (CenteredTightReservedRaw.idx g.val j.val))).map _
  rw [eq,←val_finRange,List.map_map]
  apply List.map_congr_left
  intro v _
  exact Prod.ext (addr g j v h) (weight g j v h)

#print axioms empty
#print axioms full
#print axioms effects
end
end RectangularH3.Centered.Tight.Reservation
