import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand162
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 25) : Nat := (#[18, 18, 18, 19, 19, 18, 18, 18, 19, 19, 18, 18, 18, 19, 19, 18, 18, 18, 19, 19, 18, 18, 18, 19, 19] : Array Nat)[i.val]!
def literalMask (i : Fin 25) : Nat := (#[140735341125376, 52772263427584, 140735341125376, 105548821823360, 281453502398336, 140735341125376, 52772263427584, 140735341125376, 105548821823360, 281453502398336, 140735341125376, 52772263427584, 140735341125376, 105548821823360, 281453502398336, 140735341125376, 52772263427584, 140735341125376, 105548821823360, 281453502398336, 140735341125376, 52772263427584, 140735341125376, 105548821823360, 281453502398336] : Array Nat)[i.val]!
def literalDiff (i : Fin 25) : Nat := size 1180 i + size 1180 (succ i) - 76

def actualPlan : Plan 25 76 1180 where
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

private theorem ha : 4 ≤ 25 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 25) : Fin 25 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 25) : Fin 25 := reverse g ⟨0,by decide⟩
def slots (g : Fin 25) : Nat := 162-(size 1180 g+size 1180 (pred g))
def cap (g : Fin 25) : Nat := 76-size 1180 g

private theorem hc : ∀ g : Fin 25, size 1180 g + size 1180 (pred g)≤162 := by decide +kernel
private abbrev Bs (g : Fin 25) := actualPlan.cyclicBanks (c:=162) ha hn hc g
private theorem hp : ∀ g, size 1180 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1180 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,7), (false,21)],[(true,4), (false,13), (true,1), (false,1)]), ([(true,7), (false,22)],[(true,3), (false,2), (true,1), (false,13)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)]), ([(true,9), (false,20)],[(true,3), (false,12), (true,1), (false,1), (true,1)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)]), ([(true,7), (false,21)],[(true,4), (false,13), (true,1), (false,1)]), ([(true,7), (false,22)],[(true,3), (false,2), (true,1), (false,13)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)]), ([(true,9), (false,20)],[(true,3), (false,12), (true,1), (false,1), (true,1)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)]), ([(true,7), (false,21)],[(true,4), (false,13), (true,1), (false,1)]), ([(true,7), (false,22)],[(true,3), (false,2), (true,1), (false,13)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)]), ([(true,9), (false,20)],[(true,3), (false,12), (true,1), (false,1), (true,1)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)]), ([(true,7), (false,21)],[(true,4), (false,13), (true,1), (false,1)]), ([(true,7), (false,22)],[(true,3), (false,2), (true,1), (false,13)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)]), ([(true,9), (false,20)],[(true,3), (false,12), (true,1), (false,1), (true,1)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)]), ([(true,7), (false,21)],[(true,4), (false,13), (true,1), (false,1)]), ([(true,7), (false,22)],[(true,3), (false,2), (true,1), (false,13)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)]), ([(true,9), (false,20)],[(true,3), (false,12), (true,1), (false,1), (true,1)]), ([(true,8), (false,5), (true,1), (false,15)],[(true,2), (false,16)])]
def secondaryData : Array Bands := #[([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,7), (true,12), (false,9)],[(false,4), (true,13), (false,1), (true,1)]), ([(false,7), (true,12), (false,10)],[(false,3), (true,2), (false,1), (true,13)]), ([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,9), (true,9), (false,11)],[(false,3), (true,12), (false,1), (true,1), (false,1)]), ([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,7), (true,12), (false,9)],[(false,4), (true,13), (false,1), (true,1)]), ([(false,7), (true,12), (false,10)],[(false,3), (true,2), (false,1), (true,13)]), ([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,9), (true,9), (false,11)],[(false,3), (true,12), (false,1), (true,1), (false,1)]), ([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,7), (true,12), (false,9)],[(false,4), (true,13), (false,1), (true,1)]), ([(false,7), (true,12), (false,10)],[(false,3), (true,2), (false,1), (true,13)]), ([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,9), (true,9), (false,11)],[(false,3), (true,12), (false,1), (true,1), (false,1)]), ([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,7), (true,12), (false,9)],[(false,4), (true,13), (false,1), (true,1)]), ([(false,7), (true,12), (false,10)],[(false,3), (true,2), (false,1), (true,13)]), ([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,9), (true,9), (false,11)],[(false,3), (true,12), (false,1), (true,1), (false,1)]), ([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,7), (true,12), (false,9)],[(false,4), (true,13), (false,1), (true,1)]), ([(false,7), (true,12), (false,10)],[(false,3), (true,2), (false,1), (true,13)]), ([(false,8), (true,5), (false,1), (true,4), (false,11)],[(false,2), (true,16)]), ([(false,9), (true,9), (false,11)],[(false,3), (true,12), (false,1), (true,1), (false,1)])]
def data (s : Bool) (g : Fin 25) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 25) : Prop :=
  let i := source s g
  let k := size 1180 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 25) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 25, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 25, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 25) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 25) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 25,
    actualRunCap (size 1180 (source false g)) (size 1180 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 25,
    slots g*cap g-(1180-size 1180 g-size 1180 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 25) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_25_76_162_band : GridSpan 25 76 162 (expected 25 76 162) := by
  have hr : expected 25 76 162 = 1180 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1180 (source false g)) (size 1180 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1180-size 1180 g-size 1180 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_25_76_162_band
end
end RectangularH3.Centered.FloorRoster.NewBand162
