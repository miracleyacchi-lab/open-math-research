import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand35_38_118
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 35) : Nat := (#[9, 10, 9, 9, 10, 10, 9, 9, 10, 10, 9, 9, 10, 10, 9, 9, 10, 10, 9, 9, 10, 10, 9, 9, 10, 10, 9, 9, 10, 10, 9, 9, 10, 10, 9] : Array Nat)[i.val]!
def literalMask (i : Fin 35) : Nat := (#[8356088, 8127456, 15598048, 8323504, 8061944, 7734240, 3932656, 8323312, 7275512, 14549984, 16515568, 4129264, 4129784, 8258528, 7209456, 8356304, 8291320, 7996400, 4063728, 7832048, 8094712, 15598576, 16646640, 6259184, 15696888, 12452848, 7799280, 8323576, 12551160, 16581616, 6226416, 8356280, 8324092, 16188400, 8323568] : Array Nat)[i.val]!
def literalDiff (i : Fin 35) : Nat := size 831 i + size 831 (succ i) - 38

def actualPlan : Plan 35 38 831 where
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

private theorem ha : 4 ≤ 35 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 35) : Fin 35 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 35) : Fin 35 := reverse g ⟨0,by decide⟩
def slots (g : Fin 35) : Nat := 118-(size 831 g+size 831 (pred g))
def cap (g : Fin 35) : Nat := 38-size 831 g

private theorem hc : ∀ g : Fin 35, size 831 g + size 831 (pred g)≤118 := by decide +kernel
private abbrev Bs (g : Fin 35) := actualPlan.cyclicBanks (c:=118) ha hn hc g
private theorem hp : ∀ g, size 831 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 831 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,4), (false,10)],[(true,2), (false,3), (true,1), (false,4)]), ([(true,4), (false,11)],[(true,1), (false,7), (true,1)]), ([(true,3), (false,5), (true,1), (false,5)],[(true,1), (false,8)]), ([(true,5), (false,9)],[(true,4), (false,5), (true,1)]), ([(true,5), (false,10)],[(true,2), (false,3), (true,1), (false,3)]), ([(true,4), (false,2), (true,1), (false,7)],[(true,2), (false,7)]), ([(true,3), (false,11)],[(true,2), (false,2), (true,1), (false,4), (true,1)]), ([(true,5), (false,9)],[(true,3), (false,2), (true,1), (false,3), (true,1)]), ([(true,4), (false,11)],[(true,3), (false,4), (true,2)]), ([(true,4), (false,4), (true,1), (false,5)],[(true,2), (false,7)]), ([(true,3), (false,11)],[(true,2), (false,4), (true,1), (false,2), (true,1)]), ([(true,5), (false,9)],[(true,3), (false,4), (true,1), (false,2)]), ([(true,4), (false,11)],[(true,3), (false,6)]), ([(true,4), (false,10)],[(true,2), (false,6), (true,1)]), ([(true,3), (false,11)],[(true,2), (false,6), (true,2)]), ([(true,5), (false,9)],[(true,3), (false,6), (true,1)]), ([(true,4), (false,11)],[(true,2), (false,3), (true,1), (false,2), (true,1)]), ([(true,4), (false,1), (true,1), (false,8)],[(true,1), (false,8)]), ([(true,3), (false,11)],[(true,1), (false,1), (true,1), (false,6), (true,1)]), ([(true,4), (false,10)],[(true,3), (false,1), (true,1), (false,4), (true,1)]), ([(true,4), (false,11)],[(true,2), (false,5), (true,2)]), ([(true,4), (false,10)],[(true,1), (false,4), (true,1), (false,3)]), ([(true,3), (false,11)],[(true,1), (false,3), (true,1), (false,4), (true,1)]), ([(true,4), (false,10)],[(true,3), (false,3), (true,1), (false,3)]), ([(true,4), (false,11)],[(true,2), (false,7)]), ([(true,4), (false,10)],[(true,1), (false,6), (true,1), (false,1)]), ([(true,3), (false,11)],[(true,1), (false,5), (true,1), (false,3)]), ([(true,4), (false,10)],[(true,3), (false,5), (true,1), (false,1)]), ([(true,4), (false,11)],[(true,1), (false,3), (true,1), (false,3), (true,1)]), ([(true,3), (false,11)],[(true,2), (false,7)]), ([(true,3), (false,11)],[(true,1), (false,7), (true,1), (false,1)]), ([(true,4), (false,10)],[(true,2), (false,1), (true,1), (false,6)]), ([(true,4), (false,11)],[(true,1), (false,5), (true,1), (false,1), (true,1)]), ([(true,3), (false,3), (true,1), (false,7)],[(true,1), (false,8)]), ([(true,2), (false,12)],[(true,2), (false,7), (true,1)])]
def secondaryData : Array Bands := #[([(false,2), (true,8), (false,4)],[(false,2), (true,7), (false,1)]), ([(false,4), (true,6), (false,4)],[(false,2), (true,3), (false,1), (true,4)]), ([(false,4), (true,5), (false,6)],[(false,1), (true,7), (false,1)]), ([(false,3), (true,5), (false,6)],[(false,1), (true,8)]), ([(false,5), (true,5), (false,4)],[(false,4), (true,5), (false,1)]), ([(false,5), (true,4), (false,6)],[(false,2), (true,3), (false,1), (true,3)]), ([(false,4), (true,2), (false,1), (true,2), (false,5)],[(false,2), (true,7)]), ([(false,3), (true,7), (false,4)],[(false,2), (true,2), (false,1), (true,4), (false,1)]), ([(false,5), (true,5), (false,4)],[(false,3), (true,2), (false,1), (true,3), (false,1)]), ([(false,4), (true,5), (false,6)],[(false,3), (true,4), (false,2)]), ([(false,4), (true,4), (false,6)],[(false,2), (true,7)]), ([(false,3), (true,7), (false,4)],[(false,2), (true,4), (false,1), (true,2), (false,1)]), ([(false,5), (true,5), (false,4)],[(false,3), (true,4), (false,1), (true,2)]), ([(false,4), (true,5), (false,6)],[(false,3), (true,6)]), ([(false,4), (true,5), (false,5)],[(false,2), (true,6), (false,1)]), ([(false,3), (true,7), (false,4)],[(false,2), (true,6), (false,2)]), ([(false,5), (true,5), (false,4)],[(false,3), (true,6), (false,1)]), ([(false,4), (true,5), (false,6)],[(false,2), (true,3), (false,1), (true,2), (false,1)]), ([(false,4), (true,1), (false,1), (true,3), (false,5)],[(false,1), (true,8)]), ([(false,3), (true,7), (false,4)],[(false,1), (true,1), (false,1), (true,6), (false,1)]), ([(false,4), (true,6), (false,4)],[(false,3), (true,1), (false,1), (true,4), (false,1)]), ([(false,4), (true,5), (false,6)],[(false,2), (true,5), (false,2)]), ([(false,4), (true,5), (false,5)],[(false,1), (true,4), (false,1), (true,3)]), ([(false,3), (true,7), (false,4)],[(false,1), (true,3), (false,1), (true,4), (false,1)]), ([(false,4), (true,6), (false,4)],[(false,3), (true,3), (false,1), (true,3)]), ([(false,4), (true,5), (false,6)],[(false,2), (true,7)]), ([(false,4), (true,5), (false,5)],[(false,1), (true,6), (false,1), (true,1)]), ([(false,3), (true,7), (false,4)],[(false,1), (true,5), (false,1), (true,3)]), ([(false,4), (true,6), (false,4)],[(false,3), (true,5), (false,1), (true,1)]), ([(false,4), (true,5), (false,6)],[(false,1), (true,3), (false,1), (true,3), (false,1)]), ([(false,3), (true,6), (false,5)],[(false,2), (true,7)]), ([(false,3), (true,7), (false,4)],[(false,1), (true,7), (false,1), (true,1)]), ([(false,4), (true,6), (false,4)],[(false,2), (true,1), (false,1), (true,6)]), ([(false,4), (true,5), (false,6)],[(false,1), (true,5), (false,1), (true,1), (false,1)]), ([(false,3), (true,3), (false,1), (true,2), (false,5)],[(false,1), (true,8)])]
def data (s : Bool) (g : Fin 35) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 35) : Prop :=
  let i := source s g
  let k := size 831 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 35) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 35, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 35, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 35) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 35) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 35,
    actualRunCap (size 831 (source false g)) (size 831 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 35,
    slots g*cap g-(831-size 831 g-size 831 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 35) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_35_38_118_band : GridSpan 35 38 118 (expected 35 38 118) := by
  have hr : expected 35 38 118 = 831 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 831 (source false g)) (size 831 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(831-size 831 g-size 831 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_35_38_118_band
end
end RectangularH3.Centered.FloorRoster.NewBand35_38_118
