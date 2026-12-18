import PairedIntervalThird187
import PairedUnitRecognition186
import SplitRoster158
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! Arithmetic input only. Original receipt pin: 1660eff1a996e3ec08a68beabc19a621409667b0.
Input JSON SHA256: ac4855d67ef5fa277f7b57bdff3dc28260f753684470edd7ec412f19675c9088. -/
namespace RectangularH3.SmallWide.Paired186.InputA24B82C201
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open scoped BigOperators
noncomputable section

def mass (g : Fin 24) : ℕ := (#[54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,55] : Array ℕ)[g.val]!
def start (g : Fin 24) : ℕ := (#[0,54,108,162,216,270,324,378,432,486,540,594,648,702,756,810,864,918,972,1026,1080,1134,1188,1242] : Array ℕ)[g.val]!
def coreWidth (g : Fin 24) : ℕ := (#[28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28] : Array ℕ)[g.val]!
def tailWidth (g : Fin 24) : ℕ := (#[26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,27] : Array ℕ)[g.val]!
def inkMask (g : Fin 24) : ℕ := (#[8716928252051456,4477211415347200,17856068902125568,13493206763044864,8848869647319040,6720215135944704,17944029832282112,17416264250818560,13440430204780544,8796093089054720,7810930670305280,4362862205599744,17873661087186944,17592186110476288,17169973645410304,16607023690940416,16325548714229760,16325548712132608,16888498661359616,2251799872405504,9007199305072640,8584986856259584,17416264317927424,35729729990361088] : Array ℕ)[g.val]!
def paint (g : Fin 24) (j : ℕ) : ℕ :=
  (g.val+2+(if (inkMask g).testBit j then 1 else 0))%24
def ink (g : Fin 24) (j : Fin (mass g)) : Fin 24 :=
  ⟨paint g j.val,Nat.mod_lt _ (by decide)⟩
theorem ink_readback (g : Fin 24) (j : Fin (mass g)) : (ink g j).val=paint g j.val := rfl

theorem endpoint : ∀ (g : Fin 24), start g+mass g≤1297 := by decide +kernel
theorem disjoint : ∀ (g h : Fin 24), g<h → start g+mass g≤start h := by decide +kernel
theorem totalMass : (∑ g,mass g)=1297 := by decide +kernel
def roster : (Σ g,Fin (mass g)) ≃ Fin 1297 := intervalRoster mass start endpoint disjoint totalMass
theorem label_readback (i : Fin 24) (j : Fin (mass i)) :
    (lab roster i j).val=start i+j.val := rfl
theorem orderedRoster (i : Fin 24) :
    StrictMono (fun j : Fin (mass i) => (roster ⟨i,j⟩).val) := by
  intro u v h
  change start i+u.val<start i+v.val
  exact Nat.add_lt_add_left h _

def next : Equiv.Perm (Fin 24) := finRotate 24
theorem noFixed : ∀ g, next g≠g := by decide +kernel
theorem massFits : ∀ g, mass g≤82 := by decide +kernel
theorem massOverlap : ∀ g i, 82-mass i≤mass g := by decide +kernel

def cap (i : Fin 24) : ℕ := mass i-(82-mass (next i))
theorem capFull : ∀ i, (82-mass (next i))+cap i=mass i := by decide +kernel
theorem coreCap : ∀ i, cap i≤coreWidth i-1 := by decide +kernel
theorem coreSize : ∀ i, (coreWidth i-1)+1=coreWidth i := by decide +kernel
theorem coreFit : ∀ i, 0+((coreWidth i-1)+1)≤mass i := by decide +kernel
theorem tailFit : ∀ i, coreWidth i+tailWidth i≤mass i := by decide +kernel
theorem tailCap : ∀ i, cap i≤coreWidth i := by decide +kernel
def leading : Fin 24 → CoreBand 82 mass next coreWidth tailWidth :=
  fun i => ⟨i,0,coreWidth i-1,cap i,capFull i,coreCap i,coreFit i,
    Or.inl ⟨rfl,coreSize i⟩⟩
def tail : Fin 24 → TailBand 82 mass next coreWidth tailWidth :=
  fun i => ⟨i,cap i,capFull i,tailFit i,tailCap i⟩
theorem tailBound : ∀ i, tailWidth (tail i).owner≤(tail i).d := by decide +kernel

#print axioms label_readback
#print axioms tailBound
end
end RectangularH3.SmallWide.Paired186.InputA24B82C201
