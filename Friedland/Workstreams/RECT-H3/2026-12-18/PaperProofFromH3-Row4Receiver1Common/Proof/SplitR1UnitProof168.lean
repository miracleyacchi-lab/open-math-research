import SplitR1Check0_168
import SplitR1Check1_168
import SplitR1Check2_168
import SplitUnitRankTemplate168
import SplitRosterPilot158
import EarlyCyclicPivotPlan97

namespace RectangularH3.SmallWide.Split168
open Matrix MvPolynomial Submodule
open RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
noncomputable section

theorem r1check (s : Fin 28) : (r1Middle s).Nodup ∧ (r1Middle s).length=26 ∧
    (r1Third s).length=26 ∧ (r1Middle s).all (fun n => n<593 && (n<39 || 79≤n))=true ∧
    ((r1Middle s).zip (r1Third s)).all (fun p => decide (r1Rule p.1 p.2))=true := by
  fin_cases s
  · exact r1check0
  · exact r1check1
  · exact r1check2
  · exact r1check3
  · exact r1check4
  · exact r1check5
  · exact r1check6
  · exact r1check7
  · exact r1check8
  · exact r1check9
  · exact r1check10
  · exact r1check11
  · exact r1check12
  · exact r1check13
  · exact r1check14
  · exact r1check15
  · exact r1check16
  · exact r1check17
  · exact r1check18
  · exact r1check19
  · exact r1check20
  · exact r1check21
  · exact r1check22
  · exact r1check23
  · exact r1check24
  · exact r1check25
  · exact r1check26
  · exact r1check27

def middle1 (s : Fin 28) (j : Fin 26) : ℕ :=
  (r1Middle s)[j.val]'(by rw [(r1check s).2.1]; exact j.isLt)
def third1 (s : Fin 28) (j : Fin 26) : ℕ :=
  (r1Third s)[j.val]'(by rw [(r1check s).2.2.1]; exact j.isLt)

theorem middle1_range (s : Fin 28) (j : Fin 26) :
    middle1 s j<593 ∧ (middle1 s j<39 ∨ 79≤middle1 s j) := by
  have hm : middle1 s j ∈ r1Middle s := List.getElem_mem _
  have ht := List.all_eq_true.mp (r1check s).2.2.2.1 _ hm
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using ht

def label1 (s : Fin 28) : Fin 26 ↪ Fin 593 where
  toFun j := ⟨middle1 s j,(middle1_range s j).1⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact (List.getElem_inj (r1check s).1).mp (congrArg Fin.val h)

def own1 : Fin 40 ↪ Fin 593 := cyclicPivotLabel97 roster 1

def r1block : UnitBlock (I:=Fin 28) (b:=66) own1 where
  labels := label1
  apart := fun s i j => by
    intro h
    have h' := congrArg Fin.val h
    change (roster ⟨1,(i : Fin (m 1))⟩).val=middle1 s j at h'
    have hh : p 1+i.val=middle1 s j := (roster_number 1 i).symm.trans h'
    change 39+i.val=middle1 s j at hh
    rcases (middle1_range s j).2 with h|h <;> omega

theorem r1_geometry_rule (s : Fin 28) (j : Fin 26) : r1Rule (middle1 s j) (third1 s j) := by
  have h : j.val<((r1Middle s).zip (r1Third s)).length := by
    rw [List.length_zip,(r1check s).2.1,(r1check s).2.2.1,min_self]
    exact j.isLt
  have hm := List.all_eq_true.mp (r1check s).2.2.2.2 _ (List.getElem_mem h)
  rw [List.getElem_zip] at hm
  exact of_decide_eq_true hm

theorem r1unit_common (E : Fin 40 ⊕ Fin 26 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ p : RawVar 593 66 → ℂ, eval p den≠0 ∧
      ∀ s, Function.Surjective (((unitPoly r1block E s).map (eval p)).mulVec) :=
  unitPoly_common r1block E den hd

#print axioms r1_geometry_rule
#print axioms r1unit_common
end
end RectangularH3.SmallWide.Split168
