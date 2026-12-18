import SplitUnitRankTemplate168
import SplitReceiver2UnitTable169
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split171
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

/-- Reusable certificate for a list of genuine, distinct, exterior middle
marks. A single check per seat suffices for all its projected columns. -/
structure UnitListOK (r start s k : ℕ) (L : List ℕ) : Prop where
  length_eq : L.length=k
  nodup : L.Nodup
  bounded : L.all (fun n => (n<r) && ((n<start) || (start+s≤n)))=true

theorem unitList_get {r start s k : ℕ} {L : List ℕ} (H : UnitListOK r start s k L)
    (i : Fin k) : let a := L[i.val]'(Nat.lt_of_lt_of_eq i.isLt H.length_eq.symm)
    a<r ∧ (a<start ∨ start+s≤a) := by
  dsimp only
  have hi : i.val<L.length := Nat.lt_of_lt_of_eq i.isLt H.length_eq.symm
  have h := List.all_eq_true.mp H.bounded _ (List.getElem_mem hi)
  simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using h

def listedUnitBlock {I : Type*} {r b s start : ℕ} (own : Fin s ↪ Fin r)
    (ownVal : ∀ i, (own i).val=start+i.val) (L : I → List ℕ)
    (H : ∀ i,UnitListOK r start s (b-s) (L i)) : UnitBlock (I:=I) (b:=b) own where
  labels t := {
    toFun := fun j => ⟨(L t)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (H t).length_eq.symm),(unitList_get (H t) j).1⟩
    inj' := fun i j h => Fin.ext ((List.getElem_inj (H t).nodup).mp (congrArg Fin.val h)) }
  apart t i j := by
    intro h
    have h₁ := congrArg Fin.val h
    change (own i).val=(L t)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (H t).length_eq.symm) at h₁
    have h₂ := (unitList_get (H t) j).2
    rw [← h₁,ownVal] at h₂
    rcases h₂ with h₂|h₂ <;> have := i.isLt <;> omega

theorem r2MiddleCheck (i : Fin 27) : UnitListOK 593 79 39 27 (r2MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own2 : Fin 39 ↪ Fin 593 := cyclicPivotLabel97 roster 2

theorem own2Val (i : Fin 39) : (own2 i).val=79+i.val := roster_number 2 i

def r2Block : UnitBlock (I:=Fin 27) (b:=66) own2 :=
  listedUnitBlock own2 own2Val r2MiddleReceipt r2MiddleCheck

theorem r2_unit_middle_common (E : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 27, Function.Surjective (((unitPoly r2Block E i).map (eval x)).mulVec) :=
  unitPoly_common r2Block E den hd

#print axioms listedUnitBlock
#print axioms r2MiddleCheck
#print axioms r2_unit_middle_common
end
end RectangularH3.SmallWide.Split171
