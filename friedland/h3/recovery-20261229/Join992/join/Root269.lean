import Root133
import Screen150
import Fourth268
namespace RectangularH3.Unified269
open Backwards107 Backwards107.YearEnd Backwards107.YearEnd.IndependentFA
set_option Elab.async false
set_option maxHeartbeats 68000000
set_option maxRecDepth 180000

abbrev before : Scope := Cut148.smaller (Charge101.unmet Unified93.fourth)
abbrev fourth : Scope := Outside.Batch.left (Packets134.Greedy.rest before)
def residual : Prop :=
  RootPortSecond198 (Charge101.unmet Unified93.second) ∧
  RootPortFourth198 fourth ∧ Box193 Unified109.finiteA ∧
  Box193 (Charge101.unmetBox Unified93.fb) ∧ Box193 (Charge101.unmetBox Unified93.fc)

theorem reduce : RootPortFourth198 before ↔ RootPortFourth198 fourth :=
  (Packets134.Greedy.halfFourth before).trans (Outside.Batch.strip _)
theorem trim : Unified133.residual ↔ residual :=
  and_congr Iff.rfl (and_congr reduce Iff.rfl)
theorem exactRoot : H3Exact ↔ residual := Unified133.exactRoot.trans trim
theorem pinned : SourceAlignment.H3 ↔ residual := Unified133.pinned.trans trim
theorem exactH3 :
    (∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2))) ↔ residual :=
  Unified133.exactH3.trans trim

theorem omitted {a b c : ℕ} (h : Outside.Batch.test a b c) : ¬ fourth a b c :=
  fun t => t.2 h

theorem paid190 : ¬fourth 48 48 190 ∧ GridSpan 48 48 190 (expected 48 48 190) :=
  ⟨omitted Outside.Batch.allThree.1,Outside.Batch.initial⟩

#check exactH3
#print residual
#print fourth
#print axioms reduce
#print axioms exactRoot
#print axioms pinned
#print axioms exactH3
#print axioms paid190
end RectangularH3.Unified269
