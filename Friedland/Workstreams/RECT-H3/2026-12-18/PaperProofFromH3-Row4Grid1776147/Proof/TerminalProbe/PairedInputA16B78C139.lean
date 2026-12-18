import PairedIntervalThird187
import PairedUnitRecognition186
import SplitRoster158
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! Arithmetic input only. Original receipt pin: 1660eff1a996e3ec08a68beabc19a621409667b0.
Input JSON SHA256: 577630a4d452d2bf9863b4c3072b7c910e79f6847f1f75ce263e970d5b020806. -/
namespace RectangularH3.SmallWide.Paired186.InputA16B78C139
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open scoped BigOperators
noncomputable section

def mass (g : Fin 16) : ℕ := (#[46,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47] : Array ℕ)[g.val]!
def start (g : Fin 16) : ℕ := (#[0,46,93,140,187,234,281,328,375,422,469,516,563,610,657,704] : Array ℕ)[g.val]!
def coreWidth (g : Fin 16) : ℕ := (#[17,18,18,18,18,18,18,18,18,18,18,18,18,18,18,17] : Array ℕ)[g.val]!
def tailWidth (g : Fin 16) : ℕ := (#[13,12,12,12,12,12,12,12,12,12,12,12,12,12,12,14] : Array ℕ)[g.val]!
def inkMask (g : Fin 16) : ℕ := (#[536895488,12288,134246400,805337088,872478720,469793792,771816448,503348736,922811904,922779392,1048641280,1056997248,524320640,1002504064,1040219904,1811971072] : Array ℕ)[g.val]!
def paint (g : Fin 16) (j : ℕ) : ℕ :=
  (g.val+2+(if (inkMask g).testBit j then 1 else 0))%16
def ink (g : Fin 16) (j : Fin (mass g)) : Fin 16 :=
  ⟨paint g j.val,Nat.mod_lt _ (by decide)⟩
theorem ink_readback (g : Fin 16) (j : Fin (mass g)) : (ink g j).val=paint g j.val := rfl

theorem endpoint : ∀ (g : Fin 16), start g+mass g≤751 := by decide +kernel
theorem disjoint : ∀ (g h : Fin 16), g<h → start g+mass g≤start h := by decide +kernel
theorem totalMass : (∑ g,mass g)=751 := by decide +kernel
def roster : (Σ g,Fin (mass g)) ≃ Fin 751 := intervalRoster mass start endpoint disjoint totalMass
theorem label_readback (i : Fin 16) (j : Fin (mass i)) :
    (lab roster i j).val=start i+j.val := rfl
theorem orderedRoster (i : Fin 16) :
    StrictMono (fun j : Fin (mass i) => (roster ⟨i,j⟩).val) := by
  intro u v h
  change start i+u.val<start i+v.val
  exact Nat.add_lt_add_left h _

def next : Equiv.Perm (Fin 16) := finRotate 16
theorem noFixed : ∀ g, next g≠g := by decide +kernel
theorem massFits : ∀ g, mass g≤78 := by decide +kernel
theorem massOverlap : ∀ g i, 78-mass i≤mass g := by decide +kernel

def cap (i : Fin 16) : ℕ := mass i-(78-mass (next i))
theorem capFull : ∀ i, (78-mass (next i))+cap i=mass i := by decide +kernel
theorem coreCap : ∀ i, cap i≤coreWidth i-1 := by decide +kernel
theorem coreSize : ∀ i, (coreWidth i-1)+1=coreWidth i := by decide +kernel
theorem coreFit : ∀ i, 0+((coreWidth i-1)+1)≤mass i := by decide +kernel
theorem tailFit : ∀ i, coreWidth i+tailWidth i≤mass i := by decide +kernel
theorem tailCap : ∀ i, cap i≤coreWidth i := by decide +kernel
def leading : Fin 16 → CoreBand 78 mass next coreWidth tailWidth :=
  fun i => ⟨i,0,coreWidth i-1,cap i,capFull i,coreCap i,coreFit i,
    Or.inl ⟨rfl,coreSize i⟩⟩
def tail : Fin 16 → TailBand 78 mass next coreWidth tailWidth :=
  fun i => ⟨i,cap i,capFull i,tailFit i,tailCap i⟩
theorem tailBound : ∀ i, tailWidth (tail i).owner≤(tail i).d := by decide +kernel

#print axioms label_readback
#print axioms tailBound
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139
