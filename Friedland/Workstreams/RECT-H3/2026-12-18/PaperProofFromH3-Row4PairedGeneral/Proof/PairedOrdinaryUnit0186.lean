import PairedUnitOrigin186
import PairedOrdinaryThird0186

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
noncomputable section

def coreWidth (i : Fin 16) : ℕ := if i=14 then 27 else 28
def tailWidth (i : Fin 16) : ℕ := if (14 : ℕ) ≤ i.val then 16 else 15
def inkMask (i : Fin 16) : ℕ :=
  (#[2190433349632,8787503108096,8504035274752,6579889922048,
      8744553439232,4088808890368,3264175161344,6528350306304,
      4329327034368,8658654068736,4123168604160,1649267441664,
      0,4191888097280,8778913193984,7679401586688] : Array ℕ)[i.val]!

def ink (i : Fin 16) (j : Fin (mass i)) : Fin 16 :=
  ⟨(i.val+2+(if j.val<coreWidth i+tailWidth i ∧ (inkMask i).testBit j.val=true
      then 1 else 0))%16,Nat.mod_lt _ (by decide)⟩

theorem orderedRoster (i : Fin 16) :
    StrictMono (fun j : Fin (mass i) => (roster ⟨i,j⟩).val) := by
  intro u v h
  change start i+u.val < start i+v.val
  exact Nat.add_lt_add_left h _

abbrev leading14 : CoreBand 71 mass next coreWidth tailWidth :=
  ⟨14,0,26,16,by decide,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩

/-- Slot 0 in the (16,71,131;689) archive is an ordinary-only block:
10 completion columns, token 602, 16 selected leading columns at
token 602, then the ordinary token 562. -/
def midReceipt00 : List ℕ :=
  [43,44,45,46,47,48,49,50,51,52,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,562]

def mid00 (j : Fin 28) : Fin 689 :=
  ⟨midReceipt00[j.val]! % 689, Nat.mod_lt _ (by decide)⟩

private theorem leading14_readback (j : Fin 16) :
    (lab roster 14 (coreSelected leading14 0 j)).val=603+j.val := by
  change start 14+(coreSelected leading14 0 j).val=603+j.val
  rw [coreSelected_val]
  change 602+(0+(if j.val<0 then j.val else j.val+1))=603+j.val
  rw [if_neg (Nat.not_lt_zero _)]
  omega

private theorem leading14_eval : lab roster 14 (coreEval leading14 0)= (602 : Fin 689) := rfl

private theorem leading14_paint (j : Fin 16) :
    ink 14 (min (coreEval leading14 0) (coreSelected leading14 0 j))=0 := by
  rw [min_eq_left (show coreEval leading14 0≤coreSelected leading14 0 j from Nat.zero_le _)]
  decide +kernel

private theorem core_literals (j : Fin 28) :
    (11≤j.val ∧ j.val<27) →
      (mid00 j).val=603+(j.val-11) ∧ mark0 0 j=(602 : Fin 689) := by
  fin_cases j <;> decide +kernel

private theorem ordinary_literals (j : Fin 28) :
    ¬(11≤j.val ∧ j.val<27) → mid00 j=mark0 0 j := by
  fin_cases j <;> decide +kernel

set_option maxHeartbeats 1000000 in
theorem ordinary_slot00_recognized (j : Fin 28) :
    UnitOrigin (b:=71) (next:=next) (W:=coreWidth) (T:=tailWidth)
      roster ink 0 (mid00 j) (mark0 0 j) := by
  by_cases h : 11≤j.val ∧ j.val<27
  · let k : Fin 16 := ⟨j.val-11,by omega⟩
    have hm : mid00 j=lab roster 14 (coreSelected leading14 0 k) := by
      apply Fin.ext
      rw [leading14_readback]
      exact (core_literals j h).1
    have he : mark0 0 j=lab roster 14 (coreEval leading14 0) := by
      rw [leading14_eval]
      exact (core_literals j h).2
    rw [hm,he]
    exact .coreRow 0 leading14 0 k (leading14_paint k)
  · rw [ordinary_literals j h]
    exact .ordinary 0 _

theorem ordinary_slot00_origin (y : ListOf 689 71) (z : ListOf 689 131)
    (H : ∀ i, Matrix (Fin 71) (Fin (71-mass i)) ℂ)
    (hH : ∀ i, QuotientSplit (labels y (lab roster i)) (H i))
    (hP : ∀ i (j : Fin (71-mass (next i)) ↪ Fin (mass i)),
      (((labels y (lab roster i))*H (next i)).submatrix j id).det≠0) :
    ∀ j : Fin 28, box (axis (0:Fin 16)) (y (mid00 j)) (z (mark0 0 j)) ∈
      sameRaw roster next (withSplitAddress roster coreWidth tailWidth ink) y z :=
  unit_block_origin_of_chart roster ink orderedRoster y z H hH hP 0
    mid00 (mark0 0) ordinary_slot00_recognized

#print axioms ordinary_slot00_origin
end
end RectangularH3.SmallWide.Paired186.Ordinary
