import PairedIntervalThird187
import PairedUnitRecognition186
import SplitRoster158
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! Arithmetic input only. Original receipt pin: 1660eff1a996e3ec08a68beabc19a621409667b0.
Input JSON SHA256: 84ca42d75345c8e450442bc2ec2f789d6a41af9608359e9c6673dc147d99ebcc. -/
namespace RectangularH3.SmallWide.Paired186.InputA17B76C147
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open scoped BigOperators
noncomputable section

def mass (g : Fin 17) : ℕ := (#[46,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[g.val]!
def start (g : Fin 17) : ℕ := (#[0,46,93,140,187,234,281,328,375,422,469,516,563,610,657,704,751] : Array ℕ)[g.val]!
def coreWidth (g : Fin 17) : ℕ := (#[29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,30] : Array ℕ)[g.val]!
def tailWidth (g : Fin 17) : ℕ := (#[17,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,17] : Array ℕ)[g.val]!
def inkMask (g : Fin 17) : ℕ := (#[0,96757023244288,63771674411008,134140418719744,135239930347520,64871186235392,140187732606976,139637976956928,105278238556160,52501680455680,138263587438592,140325171740672,35046933381120,138401026400256,140531330179072,65695819988992,67070209359872] : Array ℕ)[g.val]!
def paint (g : Fin 17) (j : ℕ) : ℕ :=
  (g.val+2+(if (inkMask g).testBit j then 1 else 0))%17
def ink (g : Fin 17) (j : Fin (mass g)) : Fin 17 :=
  ⟨paint g j.val,Nat.mod_lt _ (by decide)⟩
theorem ink_readback (g : Fin 17) (j : Fin (mass g)) : (ink g j).val=paint g j.val := rfl

theorem endpoint : ∀ (g : Fin 17), start g+mass g≤798 := by decide +kernel
theorem disjoint : ∀ (g h : Fin 17), g<h → start g+mass g≤start h := by decide +kernel
theorem totalMass : (∑ g,mass g)=798 := by decide +kernel
def roster : (Σ g,Fin (mass g)) ≃ Fin 798 := intervalRoster mass start endpoint disjoint totalMass
theorem label_readback (i : Fin 17) (j : Fin (mass i)) :
    (lab roster i j).val=start i+j.val := rfl
theorem orderedRoster (i : Fin 17) :
    StrictMono (fun j : Fin (mass i) => (roster ⟨i,j⟩).val) := by
  intro u v h
  change start i+u.val<start i+v.val
  exact Nat.add_lt_add_left h _

def next : Equiv.Perm (Fin 17) := finRotate 17
theorem noFixed : ∀ g, next g≠g := by decide +kernel
theorem massFits : ∀ g, mass g≤76 := by decide +kernel
theorem massOverlap : ∀ g i, 76-mass i≤mass g := by decide +kernel

def cap (i : Fin 17) : ℕ := mass i-(76-mass (next i))
theorem capFull : ∀ i, (76-mass (next i))+cap i=mass i := by decide +kernel
theorem coreCap : ∀ i, cap i≤coreWidth i-1 := by decide +kernel
theorem coreSize : ∀ i, (coreWidth i-1)+1=coreWidth i := by decide +kernel
theorem coreFit : ∀ i, 0+((coreWidth i-1)+1)≤mass i := by decide +kernel
theorem tailFit : ∀ i, coreWidth i+tailWidth i≤mass i := by decide +kernel
theorem tailCap : ∀ i, cap i≤coreWidth i := by decide +kernel
def leading : Fin 17 → CoreBand 76 mass next coreWidth tailWidth :=
  fun i => ⟨i,0,coreWidth i-1,cap i,capFull i,coreCap i,coreFit i,
    Or.inl ⟨rfl,coreSize i⟩⟩
def tail : Fin 17 → TailBand 76 mass next coreWidth tailWidth :=
  fun i => ⟨i,cap i,capFull i,tailFit i,tailCap i⟩
theorem tailBound : ∀ i, tailWidth (tail i).owner≤(tail i).d := by decide +kernel

#print axioms label_readback
#print axioms tailBound
end
end RectangularH3.SmallWide.Paired186.InputA17B76C147
