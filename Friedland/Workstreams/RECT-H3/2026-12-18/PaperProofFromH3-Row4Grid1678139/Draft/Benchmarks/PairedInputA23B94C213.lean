import PairedIntervalThird187
import PairedUnitRecognition186
import SplitRoster158
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! Arithmetic input only. Original receipt pin: 1660eff1a996e3ec08a68beabc19a621409667b0.
Input JSON SHA256: f57263d8a73a735fdbbe3661f1e6f7df801c0065ae8f0f035eb28e6eeaff9c9b. -/
namespace RectangularH3.SmallWide.Paired186.InputA23B94C213
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open scoped BigOperators
noncomputable section

def mass (g : Fin 23) : ℕ := (#[61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,62] : Array ℕ)[g.val]!
def start (g : Fin 23) : ℕ := (#[0,61,122,183,244,305,366,427,488,549,610,671,732,793,854,915,976,1037,1098,1159,1220,1281,1342] : Array ℕ)[g.val]!
def coreWidth (g : Fin 23) : ℕ := (#[33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,32,33] : Array ℕ)[g.val]!
def tailWidth (g : Fin 23) : ℕ := (#[28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,29,29] : Array ℕ)[g.val]!
def inkMask (g : Fin 23) : ℕ := (#[2304717109574762496,2286702711065280512,575334852663967744,2300213509946867712,2231533615629467648,1724878657550286848,2294584010411606016,2229281815814733824,571957152940294144,2296835810223194112,2278821411713712128,2296835810185445376,2287828610897149952,2143713422880014336,2125699024370532352,2269814212362502144,2233785415377092608,432345564428894208,1585267068834414592,0,2260807013200035840,2015360833783070720,2303591209936355328] : Array ℕ)[g.val]!
def paint (g : Fin 23) (j : ℕ) : ℕ :=
  (g.val+2+(if (inkMask g).testBit j then 1 else 0))%23
def ink (g : Fin 23) (j : Fin (mass g)) : Fin 23 :=
  ⟨paint g j.val,Nat.mod_lt _ (by decide)⟩
theorem ink_readback (g : Fin 23) (j : Fin (mass g)) : (ink g j).val=paint g j.val := rfl

theorem endpoint : ∀ (g : Fin 23), start g+mass g≤1404 := by decide +kernel
theorem disjoint : ∀ (g h : Fin 23), g<h → start g+mass g≤start h := by decide +kernel
theorem totalMass : (∑ g,mass g)=1404 := by decide +kernel
def roster : (Σ g,Fin (mass g)) ≃ Fin 1404 := intervalRoster mass start endpoint disjoint totalMass
theorem label_readback (i : Fin 23) (j : Fin (mass i)) :
    (lab roster i j).val=start i+j.val := rfl
theorem orderedRoster (i : Fin 23) :
    StrictMono (fun j : Fin (mass i) => (roster ⟨i,j⟩).val) := by
  intro u v h
  change start i+u.val<start i+v.val
  exact Nat.add_lt_add_left h _

def next : Equiv.Perm (Fin 23) := finRotate 23
theorem noFixed : ∀ g, next g≠g := by decide +kernel
theorem massFits : ∀ g, mass g≤94 := by decide +kernel
theorem massOverlap : ∀ g i, 94-mass i≤mass g := by decide +kernel

def cap (i : Fin 23) : ℕ := mass i-(94-mass (next i))
theorem capFull : ∀ i, (94-mass (next i))+cap i=mass i := by decide +kernel
theorem coreCap : ∀ i, cap i≤coreWidth i-1 := by decide +kernel
theorem coreSize : ∀ i, (coreWidth i-1)+1=coreWidth i := by decide +kernel
theorem coreFit : ∀ i, 0+((coreWidth i-1)+1)≤mass i := by decide +kernel
theorem tailFit : ∀ i, coreWidth i+tailWidth i≤mass i := by decide +kernel
theorem tailCap : ∀ i, cap i≤coreWidth i := by decide +kernel
def leading : Fin 23 → CoreBand 94 mass next coreWidth tailWidth :=
  fun i => ⟨i,0,coreWidth i-1,cap i,capFull i,coreCap i,coreFit i,
    Or.inl ⟨rfl,coreSize i⟩⟩
def tail : Fin 23 → TailBand 94 mass next coreWidth tailWidth :=
  fun i => ⟨i,cap i,capFull i,tailFit i,tailCap i⟩
theorem tailBound : ∀ i, tailWidth (tail i).owner≤(tail i).d := by decide +kernel

#print axioms label_readback
#print axioms tailBound
end
end RectangularH3.SmallWide.Paired186.InputA23B94C213
