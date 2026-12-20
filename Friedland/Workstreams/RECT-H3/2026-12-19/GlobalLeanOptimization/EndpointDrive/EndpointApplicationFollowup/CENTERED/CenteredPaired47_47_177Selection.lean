import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand47_47_177
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 47) : Nat := (#[14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14] : Array Nat)[i.val]!
def literalMask (i : Fin 47) : Nat := (#[526401472, 2143321024, 2137030592, 2145419200, 2145415136, 2129690592, 2145419248, 2012250096, 2146991984, 1073250288, 2113437688, 2147254248, 2147252216, 2145418208, 1069563840, 398475200, 1069580160, 1874886592, 2145418176, 2145419104, 2145402848, 2146465760, 2146467696, 2146451440, 2113437680, 2145943544, 2012774392, 2143059960, 1610383352, 1876983776, 2137014208, 262160320, 2134933440, 2143322048, 1876983744, 2111864800, 2146467744, 2146459616, 2146467312, 2146992080, 2146988016, 2146991992, 2146975736, 2130477048, 2146992124, 2145419232, 2145401792] : Array Nat)[i.val]!
def literalDiff (i : Fin 47) : Nat := size 1454 i + size 1454 (succ i) - 47

def actualPlan : Plan 47 47 1454 where
  ha := by decide
  hr := by decide
  next := succ
  primary := succ ∘ succ
  secondary := succ ∘ succ ∘ succ
  tail := literalTail
  diff := literalDiff
  mask := literalMask
  tailFits := by decide +kernel
  debt := by decide +kernel
  protectedCore := by decide +kernel
  protectedTail := by decide +kernel
  width := by decide +kernel
  sizeFits := by decide +kernel

private theorem ha : 4 ≤ 47 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 47) : Fin 47 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 47) : Fin 47 := reverse g ⟨0,by decide⟩
def slots (g : Fin 47) : Nat := 177-(size 1454 g+size 1454 (pred g))
def cap (g : Fin 47) : Nat := 47-size 1454 g

private theorem hc : ∀ g : Fin 47, size 1454 g + size 1454 (pred g)≤177 := by decide +kernel
private abbrev Bs (g : Fin 47) := actualPlan.cyclicBanks (c:=177) ha hn hc g
private theorem hp : ∀ g, size 1454 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1454 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,5), (false,11)],[(true,5), (false,10)]), ([(true,6), (false,4), (true,1), (false,6)],[(true,4), (false,10)]), ([(true,6), (false,10)],[(true,5), (false,2), (true,1), (false,5), (true,1)]), ([(true,6), (false,4), (true,1), (false,5)],[(true,6), (false,9)]), ([(true,6), (false,10)],[(true,5), (false,2), (true,1), (false,7)]), ([(true,6), (false,10)],[(true,5), (false,10)]), ([(true,5), (false,7), (true,1), (false,3)],[(true,5), (false,10)]), ([(true,5), (false,11)],[(true,4), (false,4), (true,1), (false,6)]), ([(true,4), (false,12)],[(true,5), (false,10)]), ([(true,4), (false,12)],[(true,4), (false,7), (true,1), (false,3)]), ([(true,4), (false,3), (true,1), (false,8)],[(true,3), (false,12)]), ([(true,4), (false,12)],[(true,3), (false,11), (true,1)]), ([(true,3), (false,13)],[(true,3), (false,6), (true,1), (false,5)]), ([(true,3), (false,1), (true,1), (false,11)],[(true,2), (false,13)]), ([(true,3), (false,8), (true,1), (false,4)],[(true,2), (false,13)]), ([(true,5), (false,5), (true,1), (false,5)],[(true,5), (false,10)]), ([(true,6), (false,11)],[(true,5), (false,8), (true,1)]), ([(true,6), (false,10)],[(true,6), (false,5), (true,1), (false,1), (true,1)]), ([(true,7), (false,9)],[(true,6), (false,8), (true,1)]), ([(true,6), (false,10)],[(true,6), (false,6), (true,1), (false,2)]), ([(true,6), (false,4), (true,1), (false,5)],[(true,5), (false,10)]), ([(true,5), (false,2), (true,1), (false,8)],[(true,5), (false,10)]), ([(true,5), (false,9), (true,1), (false,1)],[(true,5), (false,10)]), ([(true,5), (false,6), (true,1), (false,4)],[(true,4), (false,11)]), ([(true,4), (false,3), (true,1), (false,8)],[(true,4), (false,11)]), ([(true,4), (false,10), (true,1), (false,1)],[(true,4), (false,11)]), ([(true,4), (false,12)],[(true,3), (false,6), (true,1), (false,5)]), ([(true,3), (false,13)],[(true,3), (false,1), (true,1), (false,10)]), ([(true,3), (false,13)],[(true,3), (false,8), (true,1), (false,3)]), ([(true,3), (false,13)],[(true,2), (false,4), (true,1), (false,8)]), ([(true,3), (false,13)],[(true,2), (false,11), (true,1), (false,1)]), ([(true,5), (false,11)],[(true,5), (false,7), (true,1), (false,2)]), ([(true,6), (false,11)],[(true,4), (false,2), (true,1), (false,7)]), ([(true,6), (false,10)],[(true,5), (false,1), (true,1), (false,5), (true,2)]), ([(true,6), (false,10)],[(true,6), (false,1), (true,1), (false,7)]), ([(true,6), (false,10)],[(true,6), (false,9)]), ([(true,6), (false,10)],[(true,5), (false,7), (true,1), (false,2)]), ([(true,5), (false,11)],[(true,5), (false,4), (true,1), (false,5)]), ([(true,5), (false,1), (true,1), (false,9)],[(true,4), (false,11)]), ([(true,5), (false,8), (true,1), (false,2)],[(true,4), (false,11)]), ([(true,4), (false,5), (true,1), (false,6)],[(true,4), (false,11)]), ([(true,4), (false,1), (true,1), (false,10)],[(true,3), (false,12)]), ([(true,4), (false,8), (true,1), (false,3)],[(true,3), (false,12)]), ([(true,3), (false,4), (true,1), (false,8)],[(true,3), (false,12)]), ([(true,3), (false,11), (true,1), (false,1)],[(true,3), (false,12)]), ([(true,3), (false,13)],[(true,2), (false,6), (true,1), (false,6)]), ([(true,2), (false,14)],[(true,3), (false,12)])]
def secondaryData : Array Bands := #[([(false,2), (true,13), (false,1)],[(false,3), (true,12)]), ([(false,5), (true,10), (false,1)],[(false,5), (true,10)]), ([(false,6), (true,4), (false,1), (true,3), (false,3)],[(false,4), (true,10)]), ([(false,6), (true,8), (false,2)],[(false,5), (true,2), (false,1), (true,5), (false,1)]), ([(false,6), (true,4), (false,1), (true,4), (false,1)],[(false,6), (true,9)]), ([(false,6), (true,9), (false,1)],[(false,5), (true,2), (false,1), (true,7)]), ([(false,6), (true,9), (false,1)],[(false,5), (true,10)]), ([(false,5), (true,7), (false,1), (true,2), (false,1)],[(false,5), (true,10)]), ([(false,5), (true,10), (false,1)],[(false,4), (true,4), (false,1), (true,6)]), ([(false,4), (true,11), (false,1)],[(false,5), (true,10)]), ([(false,4), (true,11), (false,1)],[(false,4), (true,7), (false,1), (true,3)]), ([(false,4), (true,3), (false,1), (true,7), (false,1)],[(false,3), (true,12)]), ([(false,4), (true,11), (false,1)],[(false,3), (true,11), (false,1)]), ([(false,3), (true,12), (false,1)],[(false,3), (true,6), (false,1), (true,5)]), ([(false,3), (true,1), (false,1), (true,10), (false,1)],[(false,2), (true,13)]), ([(false,3), (true,8), (false,1), (true,3), (false,1)],[(false,2), (true,13)]), ([(false,5), (true,5), (false,1), (true,4), (false,1)],[(false,5), (true,10)]), ([(false,6), (true,8), (false,3)],[(false,5), (true,8), (false,1)]), ([(false,6), (true,8), (false,2)],[(false,6), (true,5), (false,1), (true,1), (false,1)]), ([(false,7), (true,8), (false,1)],[(false,6), (true,8), (false,1)]), ([(false,6), (true,9), (false,1)],[(false,6), (true,6), (false,1), (true,2)]), ([(false,6), (true,4), (false,1), (true,4), (false,1)],[(false,5), (true,10)]), ([(false,5), (true,2), (false,1), (true,7), (false,1)],[(false,5), (true,10)]), ([(false,5), (true,9), (false,2)],[(false,5), (true,10)]), ([(false,5), (true,6), (false,1), (true,3), (false,1)],[(false,4), (true,11)]), ([(false,4), (true,3), (false,1), (true,7), (false,1)],[(false,4), (true,11)]), ([(false,4), (true,10), (false,2)],[(false,4), (true,11)]), ([(false,4), (true,11), (false,1)],[(false,3), (true,6), (false,1), (true,5)]), ([(false,3), (true,12), (false,1)],[(false,3), (true,1), (false,1), (true,10)]), ([(false,3), (true,12), (false,1)],[(false,3), (true,8), (false,1), (true,3)]), ([(false,3), (true,12), (false,1)],[(false,2), (true,4), (false,1), (true,8)]), ([(false,3), (true,12), (false,1)],[(false,2), (true,11), (false,1), (true,1)]), ([(false,5), (true,10), (false,1)],[(false,5), (true,7), (false,1), (true,2)]), ([(false,6), (true,8), (false,3)],[(false,4), (true,2), (false,1), (true,7)]), ([(false,6), (true,8), (false,2)],[(false,5), (true,1), (false,1), (true,5), (false,2)]), ([(false,6), (true,9), (false,1)],[(false,6), (true,1), (false,1), (true,7)]), ([(false,6), (true,9), (false,1)],[(false,6), (true,9)]), ([(false,6), (true,9), (false,1)],[(false,5), (true,7), (false,1), (true,2)]), ([(false,5), (true,10), (false,1)],[(false,5), (true,4), (false,1), (true,5)]), ([(false,5), (true,1), (false,1), (true,8), (false,1)],[(false,4), (true,11)]), ([(false,5), (true,8), (false,1), (true,1), (false,1)],[(false,4), (true,11)]), ([(false,4), (true,5), (false,1), (true,5), (false,1)],[(false,4), (true,11)]), ([(false,4), (true,1), (false,1), (true,9), (false,1)],[(false,3), (true,12)]), ([(false,4), (true,8), (false,1), (true,2), (false,1)],[(false,3), (true,12)]), ([(false,3), (true,4), (false,1), (true,7), (false,1)],[(false,3), (true,12)]), ([(false,3), (true,11), (false,2)],[(false,3), (true,12)]), ([(false,3), (true,12), (false,1)],[(false,2), (true,6), (false,1), (true,6)])]
def data (s : Bool) (g : Fin 47) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 47) : Prop :=
  let i := source s g
  let k := size 1454 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 47) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 47, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 47, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 47) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 47) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 47,
    actualRunCap (size 1454 (source false g)) (size 1454 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 47,
    slots g*cap g-(1454-size 1454 g-size 1454 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 47) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_47_47_177_band : GridSpan 47 47 177 (expected 47 47 177) := by
  have hr : expected 47 47 177 = 1454 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1454 (source false g)) (size 1454 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1454-size 1454 g-size 1454 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_47_47_177_band
end
end RectangularH3.Centered.FloorRoster.NewBand47_47_177
