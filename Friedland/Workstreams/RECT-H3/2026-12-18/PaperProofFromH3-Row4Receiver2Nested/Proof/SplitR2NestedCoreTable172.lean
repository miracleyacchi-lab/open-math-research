import SplitR2NestedCoreOrigin172

namespace RectangularH3.SmallWide.Split171
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split167
open RectangularH3.SmallWide.Split169
noncomputable section

/-- Each combination descriptor is (owner, tail position, surviving
donor-frame position), in the original archive column order. -/
def r2CoreList (s : Fin 12) : List (Option (ℕ × ℕ × ℕ)) := match s.val with
  | 0 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,0,0),some (0,0,1),some (0,0,2),some (0,0,3),some (0,0,4),some (0,0,5),some (0,0,6),some (0,0,7),some (0,0,8),some (0,0,9),some (0,0,10),some (0,0,11),some (0,0,12)]
  | 1 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,1,1),some (0,1,2),some (0,1,3),some (0,1,4),some (0,1,5),some (0,1,6),some (0,1,7),some (0,1,8),some (0,1,9),some (0,1,10),some (0,1,11),some (0,1,12)]
  | 2 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,2,2),some (0,2,3),some (0,2,4),some (0,2,5),some (0,2,6),some (0,2,7),some (0,2,8),some (0,2,9),some (0,2,10),some (0,2,11),some (0,2,12)]
  | 3 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,3,3),some (0,3,4),some (0,3,5),some (0,3,6),some (0,3,7),some (0,3,8),some (0,3,9),some (0,3,10),some (0,3,11),some (0,3,12)]
  | 4 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,4,4),some (0,4,5),some (0,4,6),some (0,4,7),some (0,4,8),some (0,4,9),some (0,4,10),some (0,4,11),some (0,4,12)]
  | 5 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,5,5),some (0,5,6),some (0,5,7),some (0,5,8),some (0,5,9),some (0,5,10),some (0,5,11),some (0,5,12)]
  | 6 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (14,6,6),some (14,6,7),some (14,6,8),some (14,6,9),some (14,6,10),some (14,6,11),some (14,6,12)]
  | 7 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (14,7,7),some (14,7,8),some (14,7,9),some (14,7,10),some (14,7,11),some (14,7,12)]
  | 8 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (14,8,8),some (14,8,9),some (14,8,10),some (14,8,11),some (14,8,12)]
  | 9 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (14,10,10),some (14,10,11),some (14,10,12)]
  | 10 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (14,11,11),some (14,11,12)]
  | 11 => [none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,11,11),some (0,11,12),none,none,none,none,none,none,none,none]
  | _ => []

def core2OK : Option (ℕ × ℕ × ℕ) × ℕ → Bool
  | (none,_) => true
  | (some (i,t,k),e) =>
    decide (t≤k ∧ k<13 ∧
      ((i=0 ∧ (t<6 ∨ t=11) ∧ e=26+t) ∨
       (i=14 ∧ t<12 ∧ (6≤t ∧ t≤8 ∨ 10≤t) ∧ e=567+t)))

theorem r2CoreCheck (s : Fin 12) : (r2CoreList s).length=27 ∧
    ((r2CoreList s).zip (r2NestedThirdReceipt s)).all core2OK=true := by
  fin_cases s <;> decide +kernel

def r2CoreLabel (s : Fin 12) (j : Fin 27) : Option (ℕ × ℕ × ℕ) :=
  (r2CoreList s)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (r2CoreCheck s).1.symm)

theorem r2_core_only (s : Fin 12) (j : Fin 27) (i t k : ℕ)
    (hrow : r2CoreLabel s j=some (i,t,k)) :
    t≤k ∧ k<13 ∧
      ((i=0 ∧ (t<6 ∨ t=11) ∧ (r2NestedThird s j).val=26+t) ∨
       (i=14 ∧ t<12 ∧ (6≤t ∧ t≤8 ∨ 10≤t) ∧ (r2NestedThird s j).val=567+t)) := by
  have ht : (r2NestedThirdReceipt s).length=27 := by fin_cases s <;> decide +kernel
  have hj : j.val<((r2CoreList s).zip (r2NestedThirdReceipt s)).length := by
    rw [List.length_zip,(r2CoreCheck s).1,ht,min_self]
    exact j.isLt
  have h := List.all_eq_true.mp (r2CoreCheck s).2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at h
  change core2OK (r2CoreLabel s j,_) = true at h
  rw [hrow] at h
  rw [r2_nested_third_mark_receipt,
    getElem!_pos (r2NestedThirdReceipt s) j.val (Nat.lt_of_lt_of_eq j.isLt ht.symm)]
  exact of_decide_eq_true h

/-- All masked core combinations of receiver 2 on the same tuple. The
caller chooses both actual quotient charts and both donor control frames;
the original pure-versus-combination ordering is untouched. -/
theorem r2_core_row_origin
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H1 : Matrix (Fin 66) (Fin 26) ℂ) (H0 : Matrix (Fin 66) (Fin 27) ℂ)
    (hH1 : QuotientSplit (labels y (lab roster 1)) H1)
    (hH0 : QuotientSplit (labels y (lab roster 0)) H0)
    (E0 : D0) (E14 : D14)
    (hE0 : ∀ j,outPart E0 j=free0 j) (hE14 : ∀ j,outPart E14 j=free14 j)
    (s : Fin 12) (j : Fin 27) (i t k : ℕ) (hrow : r2CoreLabel s j=some (i,t,k))
    (hk : k<13) :
    box (axis (2 : Fin 15))
      (if i=0 then r2_core0 E0 y H1 ⟨k,hk⟩ else r2_core14 E14 y H0 ⟨k,hk⟩)
      (z (r2NestedThird s j)) ∈ sameRaw roster next address y z := by
  obtain ⟨htk,_,h|h⟩ := r2_core_only s j i t k hrow
  · obtain ⟨rfl,ht,he⟩ := h
    let u : Fin (tails 0) := ⟨t,by change t<13; rcases ht with h|h <;> omega⟩
    have he' : r2NestedThird s j=lab roster 0 (evalAt 0 (by decide) u) := by
      apply Fin.ext
      change (r2NestedThird s j).val=0+(26+t)
      omega
    rw [if_pos rfl,he']
    exact r2_core0_origin y z H1 hH1 E0 hE0 u ht ⟨k,hk⟩ htk
  · obtain ⟨rfl,ht,hp,he⟩ := h
    let u : Fin (tails 14) := ⟨t,ht⟩
    have he' : r2NestedThird s j=lab roster 14 (evalAt 14 (by decide) u) := by
      apply Fin.ext
      change (r2NestedThird s j).val=553+(14+t)
      omega
    rw [if_neg (by decide : (14 : ℕ)≠0),he']
    exact r2_core14_origin y z H0 hH0 E14 hE14 u hp ⟨k,hk⟩ htk

#print axioms r2_core_row_origin
end
end RectangularH3.SmallWide.Split171
