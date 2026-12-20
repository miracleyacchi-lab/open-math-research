import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand46_75_225
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 46) : Nat := (#[23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24] : Array Nat)[i.val]!
def literalMask (i : Fin 46) : Nat := (#[562674010161088, 422210325970880, 562810375372736, 562947812228992, 562947814324096, 562945666318208, 562928486973312, 560746643586816, 281466395164416, 562666493968128, 562941370826240, 562941371873792, 562932781874688, 562945666711424, 562943527747520, 562939232780224, 562948888067904, 562947814260672, 562947814326144, 562398058512256, 562945662648192, 562808227889024, 562945665793792, 562945666841344, 562941371744000, 422195293585152, 562666493967872, 562932781415936, 562945665793920, 562947822712768, 562879103238080, 562914528329664, 562947813801920, 562930634457024, 558549767815040, 562947814325888, 562945666776960, 422203883519872, 562670788935424, 562941370826496, 562907012136704, 560742348619264, 422195293584896, 422210325970688, 562947822698432, 1125348020322240] : Array Nat)[i.val]!
def literalDiff (i : Fin 46) : Nat := size 2257 i + size 2257 (succ i) - 75

def actualPlan : Plan 46 75 2257 where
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

private theorem ha : 4 ≤ 46 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 46) : Fin 46 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 46) : Fin 46 := reverse g ⟨0,by decide⟩
def slots (g : Fin 46) : Nat := 225-(size 2257 g+size 2257 (pred g))
def cap (g : Fin 46) : Nat := 75-size 2257 g

private theorem hc : ∀ g : Fin 46, size 2257 g + size 2257 (pred g)≤225 := by decide +kernel
private abbrev Bs (g : Fin 46) := actualPlan.cyclicBanks (c:=225) ha hn hc g
private theorem hp : ∀ g, size 2257 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 2257 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,6), (false,8), (true,1), (false,10)],[(true,6), (false,18)]), ([(true,6), (false,20)],[(true,5), (false,8), (true,1), (false,10)]), ([(true,6), (false,20)],[(true,4), (false,8), (true,1), (false,10)]), ([(true,6), (false,20)],[(true,5), (false,16), (true,1), (false,1)]), ([(true,6), (false,20)],[(true,5), (false,6), (true,1), (false,11)]), ([(true,7), (false,14), (true,1), (false,4)],[(true,5), (false,18)]), ([(true,7), (false,4), (true,1), (false,14)],[(true,5), (false,18)]), ([(true,7), (false,12), (true,1), (false,6)],[(true,6), (false,17)]), ([(true,7), (false,19)],[(true,6), (false,2), (true,1), (false,14)]), ([(true,8), (false,18)],[(true,6), (false,9), (true,1), (false,7)]), ([(true,8), (false,18)],[(true,7), (false,15), (true,1)]), ([(true,8), (false,18)],[(true,7), (false,5), (true,1), (false,10)]), ([(true,9), (false,11), (true,1), (false,5)],[(true,7), (false,16)]), ([(true,9), (false,1), (true,1), (false,15)],[(true,7), (false,16)]), ([(true,9), (false,7), (true,1), (false,9)],[(true,8), (false,15)]), ([(true,7), (false,10), (true,1), (false,8)],[(true,6), (false,17)]), ([(true,6), (false,19)],[(true,6), (false,1), (true,1), (false,16)]), ([(true,6), (false,20)],[(true,5), (false,2), (true,1), (false,15), (true,1)]), ([(true,6), (false,1), (true,1), (false,18)],[(true,4), (false,19)]), ([(true,6), (false,10), (true,1), (false,9)],[(true,5), (false,18)]), ([(true,7), (false,19)],[(true,5), (false,18)]), ([(true,7), (false,19)],[(true,5), (false,8), (true,1), (false,9)]), ([(true,7), (false,15), (true,1), (false,3)],[(true,6), (false,17)]), ([(true,7), (false,19)],[(true,6), (false,5), (true,1), (false,11)]), ([(true,8), (false,12), (true,1), (false,5)],[(true,6), (false,17)]), ([(true,8), (false,2), (true,1), (false,15)],[(true,6), (false,17)]), ([(true,8), (false,9), (true,1), (false,8)],[(true,7), (false,16)]), ([(true,8), (false,18)],[(true,8), (false,13), (true,1), (false,1)]), ([(true,9), (false,17)],[(true,7), (false,5), (true,1), (false,10)]), ([(true,9), (false,10), (true,1), (false,6)],[(true,8), (false,15)]), ([(true,7), (false,13), (true,1), (false,5)],[(true,6), (false,17)]), ([(true,6), (false,5), (true,1), (false,13)],[(true,6), (false,18)]), ([(true,6), (false,20)],[(true,5), (false,5), (true,1), (false,12), (true,1)]), ([(true,6), (false,20)],[(true,4), (false,5), (true,1), (false,13)]), ([(true,6), (false,13), (true,1), (false,6)],[(true,5), (false,18)]), ([(true,6), (false,20)],[(true,5), (false,3), (true,1), (false,14)]), ([(true,7), (false,19)],[(true,5), (false,11), (true,1), (false,6)]), ([(true,7), (false,1), (true,1), (false,17)],[(true,5), (false,18)]), ([(true,7), (false,9), (true,1), (false,9)],[(true,6), (false,17)]), ([(true,7), (false,19)],[(true,7), (false,14), (true,1), (false,1)]), ([(true,8), (false,18)],[(true,6), (false,6), (true,1), (false,10)]), ([(true,8), (false,12), (true,1), (false,5)],[(true,7), (false,16)]), ([(true,8), (false,18)],[(true,7), (false,2), (true,1), (false,13)]), ([(true,9), (false,17)],[(true,7), (false,8), (true,1), (false,7)]), ([(true,9), (false,17)],[(true,8), (false,13), (true,1), (false,1)]), ([(true,8), (false,18)],[(true,5), (false,16), (true,1), (false,1)])]
def secondaryData : Array Bands := #[([(false,8), (true,15), (false,3)],[(false,5), (true,16), (false,1), (true,1)]), ([(false,6), (true,8), (false,1), (true,9), (false,1)],[(false,6), (true,18)]), ([(false,6), (true,18), (false,2)],[(false,5), (true,8), (false,1), (true,10)]), ([(false,6), (true,17), (false,3)],[(false,4), (true,8), (false,1), (true,10)]), ([(false,6), (true,17), (false,3)],[(false,5), (true,16), (false,1), (true,1)]), ([(false,6), (true,17), (false,3)],[(false,5), (true,6), (false,1), (true,11)]), ([(false,7), (true,14), (false,1), (true,1), (false,3)],[(false,5), (true,18)]), ([(false,7), (true,4), (false,1), (true,11), (false,3)],[(false,5), (true,18)]), ([(false,7), (true,12), (false,1), (true,3), (false,3)],[(false,6), (true,17)]), ([(false,7), (true,16), (false,3)],[(false,6), (true,2), (false,1), (true,14)]), ([(false,8), (true,15), (false,3)],[(false,6), (true,9), (false,1), (true,7)]), ([(false,8), (true,15), (false,3)],[(false,7), (true,15), (false,1)]), ([(false,8), (true,15), (false,3)],[(false,7), (true,5), (false,1), (true,10)]), ([(false,9), (true,11), (false,1), (true,2), (false,3)],[(false,7), (true,16)]), ([(false,9), (true,1), (false,1), (true,12), (false,3)],[(false,7), (true,16)]), ([(false,9), (true,7), (false,1), (true,6), (false,3)],[(false,8), (true,15)]), ([(false,7), (true,10), (false,1), (true,5), (false,3)],[(false,6), (true,17)]), ([(false,6), (true,18), (false,1)],[(false,6), (true,1), (false,1), (true,16)]), ([(false,6), (true,18), (false,2)],[(false,5), (true,2), (false,1), (true,15), (false,1)]), ([(false,6), (true,1), (false,1), (true,15), (false,3)],[(false,4), (true,19)]), ([(false,6), (true,10), (false,1), (true,6), (false,3)],[(false,5), (true,18)]), ([(false,7), (true,16), (false,3)],[(false,5), (true,18)]), ([(false,7), (true,16), (false,3)],[(false,5), (true,8), (false,1), (true,9)]), ([(false,7), (true,15), (false,4)],[(false,6), (true,17)]), ([(false,7), (true,16), (false,3)],[(false,6), (true,5), (false,1), (true,11)]), ([(false,8), (true,12), (false,1), (true,2), (false,3)],[(false,6), (true,17)]), ([(false,8), (true,2), (false,1), (true,12), (false,3)],[(false,6), (true,17)]), ([(false,8), (true,9), (false,1), (true,5), (false,3)],[(false,7), (true,16)]), ([(false,8), (true,15), (false,3)],[(false,8), (true,13), (false,1), (true,1)]), ([(false,9), (true,14), (false,3)],[(false,7), (true,5), (false,1), (true,10)]), ([(false,9), (true,10), (false,1), (true,3), (false,3)],[(false,8), (true,15)]), ([(false,7), (true,13), (false,1), (true,2), (false,3)],[(false,6), (true,17)]), ([(false,6), (true,5), (false,1), (true,12), (false,1)],[(false,6), (true,18)]), ([(false,6), (true,18), (false,2)],[(false,5), (true,5), (false,1), (true,12), (false,1)]), ([(false,6), (true,17), (false,3)],[(false,4), (true,5), (false,1), (true,13)]), ([(false,6), (true,13), (false,1), (true,3), (false,3)],[(false,5), (true,18)]), ([(false,6), (true,17), (false,3)],[(false,5), (true,3), (false,1), (true,14)]), ([(false,7), (true,16), (false,3)],[(false,5), (true,11), (false,1), (true,6)]), ([(false,7), (true,1), (false,1), (true,14), (false,3)],[(false,5), (true,18)]), ([(false,7), (true,9), (false,1), (true,6), (false,3)],[(false,6), (true,17)]), ([(false,7), (true,16), (false,3)],[(false,7), (true,14), (false,1), (true,1)]), ([(false,8), (true,15), (false,3)],[(false,6), (true,6), (false,1), (true,10)]), ([(false,8), (true,12), (false,1), (true,2), (false,3)],[(false,7), (true,16)]), ([(false,8), (true,15), (false,3)],[(false,7), (true,2), (false,1), (true,13)]), ([(false,9), (true,14), (false,3)],[(false,7), (true,8), (false,1), (true,7)]), ([(false,9), (true,14), (false,3)],[(false,8), (true,13), (false,1), (true,1)])]
def data (s : Bool) (g : Fin 46) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 46) : Prop :=
  let i := source s g
  let k := size 2257 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 46) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 46, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 46, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 46) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 46) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 46,
    actualRunCap (size 2257 (source false g)) (size 2257 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 46,
    slots g*cap g-(2257-size 2257 g-size 2257 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 46) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_46_75_225_band : GridSpan 46 75 225 (expected 46 75 225) := by
  have hr : expected 46 75 225 = 2257 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 2257 (source false g)) (size 2257 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(2257-size 2257 g-size 2257 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_46_75_225_band
end
end RectangularH3.Centered.FloorRoster.NewBand46_75_225
