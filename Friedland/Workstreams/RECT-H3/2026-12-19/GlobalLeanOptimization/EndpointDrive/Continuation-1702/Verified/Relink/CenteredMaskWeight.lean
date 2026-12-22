import CenteredHistogramPair

namespace RectangularH3.Centered
open Packet
noncomputable section

/-- The arithmetic decoder uses only local positions and a numerical color map.
A binary mask is the special case whose colors are the two destinations. -/
def rawPick (k v j : ℕ) : ℕ :=
  if v < k then (if j < v then j else j+1)
  else (if j < v-k then k+j else j-(v-k))

def rawColor (paint : ℕ → ℕ) (k v j : ℕ) : ℕ :=
  let z := rawPick k v j
  if v < k then paint (min v z) else if z < k then paint v else paint z

def rawWeight (paint : ℕ → ℕ) (k d g v : ℕ) : ℕ :=
  1 + ((List.range d).filter fun j => rawColor paint k v j == g).length

theorem val_finRange_generic (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp [List.getElem_range]

variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}

theorem rawColor_eq (i : Fin a) (paint : ℕ → ℕ)
    (hpaint : ∀ v : Fin (C.roster.n i), paint v.val = (C.color (C.roster.block i v)).val)
    (v : Fin (C.roster.n i)) (j : Fin (C.diff i)) :
    rawColor paint (C.core i) v.val j.val = ((C.packet i).selectedColor v j).val := by
  let z := (C.packet i).selected v j
  have hz : z.val = rawPick (C.core i) v.val j.val := rfl
  have hmin : min (C.roster.block i v) (C.roster.block i z) =
      C.roster.block i (min v z) := by
    have hm : Monotone (C.roster.block i) := by
      intro x y h
      rcases h.eq_or_lt with ht | ht
      · rw [ht]
      · exact (C.roster.ordered i _ _ ht).le
    exact hm.map_min.symm
  unfold rawColor
  rw [← hz]
  change _ = (if v.val < C.core i then C.color (min (C.roster.block i v) (C.roster.block i z))
      else if z.val < C.core i then C.color (C.roster.block i v) else C.color (C.roster.block i z)).val
  rw [hmin]
  simp only [apply_ite Fin.val, ← hpaint]
  rfl

theorem weight_eq (V : Bank.SlotMap B) (j : Fin B.depth) (hj : V.active j = true)
    (paint : ℕ → ℕ)
    (hpaint : ∀ v : Fin (C.roster.n (B.idx j.succ)),
      paint v.val = (C.color (C.roster.block (B.idx j.succ) v)).val)
    (v : Fin (C.roster.n (B.idx j.succ))) :
    (V.labelRows j v).length =
      rawWeight paint (C.core (B.idx j.succ)) (C.diff (B.idx j.succ)) g.val v.val := by
  unfold Bank.SlotMap.labelRows Bank.SlotMap.derivative rawWeight
  simp only [hj, if_true, List.length_cons, List.length_map, Nat.add_comm 1]
  apply congrArg Nat.succ
  rw [← val_finRange_generic, List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Function.comp_apply, beq_iff_eq, Fin.ext_iff]
  rw [rawColor_eq (B.idx j.succ) paint hpaint]

#print axioms weight_eq
end
end RectangularH3.Centered
