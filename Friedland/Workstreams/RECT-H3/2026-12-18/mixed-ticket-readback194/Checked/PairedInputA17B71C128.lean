import PairedIntervalThird187
import PairedUnitRecognition186
import SplitRoster158
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! Arithmetic input only. Original receipt pin: 1660eff1a996e3ec08a68beabc19a621409667b0.
Input JSON SHA256: 9f6f63b51653570360ae95e6b3fde3c1c2ab59c2e88cbe03ffdbab6c3eb7638e. -/
namespace RectangularH3.SmallWide.Paired186.InputA17B71C128
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open scoped BigOperators
noncomputable section

def mass (g : Fin 17) : ℕ := (#[42,42,43,42,43,42,43,42,43,42,43,42,43,42,43,42,43] : Array ℕ)[g.val]!
def start (g : Fin 17) : ℕ := (#[0,42,84,127,169,212,254,297,339,382,424,467,509,552,594,637,679] : Array ℕ)[g.val]!
def coreWidth (g : Fin 17) : ℕ := (#[29,28,29,28,29,28,29,28,29,28,29,28,29,28,29,28,29] : Array ℕ)[g.val]!
def tailWidth (g : Fin 17) : ℕ := (#[13,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14] : Array ℕ)[g.val]!
def inkMask (g : Fin 17) : ℕ := (#[3161095929856,0,1786706395136,2199023255552,8658654068736,687194767360,8727373545472,4191888080896,6528350298112,4226247819264,7662221664256,4294967304192,8504035254272,4346506911744,4312147177472,4380866650112,3229815406592] : Array ℕ)[g.val]!
def paint (g : Fin 17) (j : ℕ) : ℕ :=
  (g.val+2+(if (inkMask g).testBit j then 1 else 0))%17
def ink (g : Fin 17) (j : Fin (mass g)) : Fin 17 :=
  ⟨paint g j.val,Nat.mod_lt _ (by decide)⟩
theorem ink_readback (g : Fin 17) (j : Fin (mass g)) : (ink g j).val=paint g j.val := rfl

theorem endpoint : ∀ (g : Fin 17), start g+mass g≤722 := by decide +kernel
theorem disjoint : ∀ (g h : Fin 17), g<h → start g+mass g≤start h := by decide +kernel
theorem totalMass : (∑ g,mass g)=722 := by decide +kernel
def roster : (Σ g,Fin (mass g)) ≃ Fin 722 := intervalRoster mass start endpoint disjoint totalMass
theorem label_readback (i : Fin 17) (j : Fin (mass i)) :
    (lab roster i j).val=start i+j.val := rfl
theorem orderedRoster (i : Fin 17) :
    StrictMono (fun j : Fin (mass i) => (roster ⟨i,j⟩).val) := by
  intro u v h
  change start i+u.val<start i+v.val
  exact Nat.add_lt_add_left h _

def next : Equiv.Perm (Fin 17) := finRotate 17
theorem noFixed : ∀ g, next g≠g := by decide +kernel
theorem massFits : ∀ g, mass g≤71 := by decide +kernel
theorem massOverlap : ∀ g i, 71-mass i≤mass g := by decide +kernel

def cap (i : Fin 17) : ℕ := mass i-(71-mass (next i))
theorem capFull : ∀ i, (71-mass (next i))+cap i=mass i := by decide +kernel
theorem coreCap : ∀ i, cap i≤coreWidth i-1 := by decide +kernel
theorem coreSize : ∀ i, (coreWidth i-1)+1=coreWidth i := by decide +kernel
theorem coreFit : ∀ i, 0+((coreWidth i-1)+1)≤mass i := by decide +kernel
theorem tailFit : ∀ i, coreWidth i+tailWidth i≤mass i := by decide +kernel
theorem tailCap : ∀ i, cap i≤coreWidth i := by decide +kernel
def leading : Fin 17 → CoreBand 71 mass next coreWidth tailWidth :=
  fun i => ⟨i,0,coreWidth i-1,cap i,capFull i,coreCap i,coreFit i,
    Or.inl ⟨rfl,coreSize i⟩⟩
def tail : Fin 17 → TailBand 71 mass next coreWidth tailWidth :=
  fun i => ⟨i,cap i,capFull i,tailFit i,tailCap i⟩
theorem tailBound : ∀ i, tailWidth (tail i).owner≤(tail i).d := by decide +kernel

#print axioms label_readback
#print axioms tailBound
end
end RectangularH3.SmallWide.Paired186.InputA17B71C128
