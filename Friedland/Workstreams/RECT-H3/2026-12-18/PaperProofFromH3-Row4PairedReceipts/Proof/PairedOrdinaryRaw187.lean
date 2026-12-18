import PairedOrdinaryRawData187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
noncomputable section

def checkRawPair (p : Option ℕ × ℕ) : Bool :=
  match p.1 with
  | none => true
  | some m => decide (m<689 ∧ rule0 m p.2)

set_option maxHeartbeats 1200000 in
theorem rawCheck0 (s : Fin 44) : (rawReceipt0 s).length=28 ∧
    ((rawReceipt0 s).zip (labels0 s)).all checkRawPair=true := by
  fin_cases s <;> decide +kernel

def rawEntry0 (s : Fin 44) (j : Fin 28) : Option ℕ :=
  (rawReceipt0 s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (rawCheck0 s).1.symm)

def rawMiddle0 (s : Fin 44) (j : Fin 28) : Option (Fin 689) :=
  (rawEntry0 s j).map fun m => ⟨m % 689,Nat.mod_lt _ (by decide)⟩

theorem raw_recognized0 (s : Fin 44) (j : Fin 28) {m : Fin 689}
    (hm : rawMiddle0 s j=some m) :
    UnitOrigin (b:=71) (next:=next) (W:=coreWidth) (T:=tailWidth)
      roster ink 0 m (mark0 s j) := by
  have hj : j.val<((rawReceipt0 s).zip (labels0 s)).length := by
    rw [List.length_zip,(rawCheck0 s).1,(checks0 s).1,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (rawCheck0 s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  change checkRawPair (rawEntry0 s j,(mark0 s j).val)=true at h
  unfold rawMiddle0 at hm
  generalize he : rawEntry0 s j = v at h hm
  cases v with
  | none => contradiction
  | some k =>
    have hk : k<689 ∧ rule0 k (mark0 s j).val := of_decide_eq_true h
    have hval : k%689=m.val := congrArg Fin.val (Option.some.inj hm)
    rw [Nat.mod_eq_of_lt hk.1] at hval
    exact recognize0 (hval ▸ hk.2)

theorem raw_origin0 (y : ListOf 689 71) (z : ListOf 689 131)
    (H : ∀ i, Matrix (Fin 71) (Fin (71-mass i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab roster i)) (H i))
    (hP : ∀ i (j : Fin (71-mass (next i)) ↪ Fin (mass i)),
      (((labels y (lab roster i))*H (next i)).submatrix j id).det≠0)
    (s : Fin 44) (j : Fin 28) {m : Fin 689} (hm : rawMiddle0 s j=some m) :
    box (axis (0:Fin 16)) (y m) (z (mark0 s j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) y z :=
  unit_origin_of_chart roster ink orderedRoster y z H hH hP 0 m (mark0 s j)
    (raw_recognized0 s j hm)

def unitMid0 (s : Fin 32) (j : Fin 28) : Fin 689 :=
  (rawMiddle0 (unitSlots0 s) j).getD 0

set_option maxHeartbeats 1200000 in
theorem unitMid0_eq (s : Fin 32) :
    ∀ j : Fin 28, rawMiddle0 (unitSlots0 s) j=some (unitMid0 s j) := by
  fin_cases s <;> decide +kernel

theorem unit_origin0 (y : ListOf 689 71) (z : ListOf 689 131)
    (H : ∀ i, Matrix (Fin 71) (Fin (71-mass i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab roster i)) (H i))
    (hP : ∀ i (j : Fin (71-mass (next i)) ↪ Fin (mass i)),
      (((labels y (lab roster i))*H (next i)).submatrix j id).det≠0)
    (s : Fin 32) (j : Fin 28) :
    box (axis (0:Fin 16)) (y (unitMid0 s j)) (z (mark0 (unitSlots0 s) j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) y z :=
  raw_origin0 y z H hH hP _ _ (unitMid0_eq s j)

#print axioms raw_origin0
#print axioms unit_origin0
end
end RectangularH3.SmallWide.Paired186.Ordinary
