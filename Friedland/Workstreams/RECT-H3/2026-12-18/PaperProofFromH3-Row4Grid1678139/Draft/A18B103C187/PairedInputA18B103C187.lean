import PairedIntervalThird187
import PairedUnitRecognition186
import SplitRoster158
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! Arithmetic input only. Original receipt pin: 1660eff1a996e3ec08a68beabc19a621409667b0.
Input JSON SHA256: a4d0b0ffbab167205cbc172437a7812ecd836106c4204324da1e0f3ca84535cd. -/
namespace RectangularH3.SmallWide.Paired186.InputA18B103C187
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open scoped BigOperators
noncomputable section

def mass (g : Fin 18) : ℕ := (#[62,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63] : Array ℕ)[g.val]!
def start (g : Fin 18) : ℕ := (#[0,62,125,188,251,314,377,440,503,566,629,692,755,818,881,944,1007,1070] : Array ℕ)[g.val]!
def coreWidth (g : Fin 18) : ℕ := (#[23,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,23] : Array ℕ)[g.val]!
def tailWidth (g : Fin 18) : ℕ := (#[16,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,17] : Array ℕ)[g.val]!
def inkMask (g : Fin 18) : ℕ := (#[137443016704,481043939328,481042497536,481040465920,481040498688,532580073472,532580106240,532582219776,532583800832,403735306240,545469194240,545469227008,545468182528,478897238016,543321749504,548689408000,541174259712,1030796328960] : Array ℕ)[g.val]!
def paint (g : Fin 18) (j : ℕ) : ℕ :=
  (g.val+2+(if (inkMask g).testBit j then 1 else 0))%18
def ink (g : Fin 18) (j : Fin (mass g)) : Fin 18 :=
  ⟨paint g j.val,Nat.mod_lt _ (by decide)⟩
theorem ink_readback (g : Fin 18) (j : Fin (mass g)) : (ink g j).val=paint g j.val := rfl

theorem endpoint : ∀ (g : Fin 18), start g+mass g≤1133 := by decide +kernel
theorem disjoint : ∀ (g h : Fin 18), g<h → start g+mass g≤start h := by decide +kernel
theorem totalMass : (∑ g,mass g)=1133 := by decide +kernel
def roster : (Σ g,Fin (mass g)) ≃ Fin 1133 := intervalRoster mass start endpoint disjoint totalMass
theorem label_readback (i : Fin 18) (j : Fin (mass i)) :
    (lab roster i j).val=start i+j.val := rfl
theorem orderedRoster (i : Fin 18) :
    StrictMono (fun j : Fin (mass i) => (roster ⟨i,j⟩).val) := by
  intro u v h
  change start i+u.val<start i+v.val
  exact Nat.add_lt_add_left h _

def next : Equiv.Perm (Fin 18) := finRotate 18
theorem noFixed : ∀ g, next g≠g := by decide +kernel
theorem massFits : ∀ g, mass g≤103 := by decide +kernel
theorem massOverlap : ∀ g i, 103-mass i≤mass g := by decide +kernel

def cap (i : Fin 18) : ℕ := mass i-(103-mass (next i))
theorem capFull : ∀ i, (103-mass (next i))+cap i=mass i := by decide +kernel
theorem coreCap : ∀ i, cap i≤coreWidth i-1 := by decide +kernel
theorem coreSize : ∀ i, (coreWidth i-1)+1=coreWidth i := by decide +kernel
theorem coreFit : ∀ i, 0+((coreWidth i-1)+1)≤mass i := by decide +kernel
theorem tailFit : ∀ i, coreWidth i+tailWidth i≤mass i := by decide +kernel
theorem tailCap : ∀ i, cap i≤coreWidth i := by decide +kernel
def leading : Fin 18 → CoreBand 103 mass next coreWidth tailWidth :=
  fun i => ⟨i,0,coreWidth i-1,cap i,capFull i,coreCap i,coreFit i,
    Or.inl ⟨rfl,coreSize i⟩⟩
def tail : Fin 18 → TailBand 103 mass next coreWidth tailWidth :=
  fun i => ⟨i,cap i,capFull i,tailFit i,tailCap i⟩
theorem tailBound : ∀ i, tailWidth (tail i).owner≤(tail i).d := by decide +kernel

#print axioms label_readback
#print axioms tailBound
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187
