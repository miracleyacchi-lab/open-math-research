import CenteredPairedBandHelpers
namespace RectangularH3.Centered.FloorRoster.NewBand25_26_80
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 25) : Nat := (#[6, 6, 6, 6, 6, 7, 7, 6, 6, 6, 6, 7, 7, 6, 6, 6, 6, 7, 7, 6, 6, 6, 6, 7, 7] : Array Nat)[i.val]!
def literalMask (i : Fin 25) : Nat := (#[62526, 13372, 26680, 20528, 60476, 14462, 129148, 62524, 14392, 8248, 48188, 29822, 126076, 56380, 28732, 57400, 30782, 23678, 113788, 31804, 22588, 45112, 27710, 14974, 64636] : Array Nat)[i.val]!
def literalDiff (i : Fin 25) : Nat := size 404 i + size 404 (succ i) - 26

def actualPlan : Plan 25 26 404 where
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
def slots (g : Fin 25) : Nat := 80-(size 404 g+size 404 (pred g))
def cap (g : Fin 25) : Nat := 26-size 404 g

private theorem hc : ∀ g : Fin 25, size 404 g + size 404 (pred g)≤80 := by decide +kernel
private abbrev Bs (g : Fin 25) := actualPlan.cyclicBanks (c:=80) ha hn hc g
private theorem hp : ∀ g, size 404 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 404 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,1), (false,8)],[(false,1), (true,1), (false,3), (true,2)]), ([(true,2), (false,8)],[(false,6), (true,1)]), ([(true,1), (false,9)],[(false,1), (true,1), (false,4)]), ([(true,2), (false,8)],[(false,1), (true,1), (false,2), (true,2)]), ([(true,3), (false,7)],[(true,1), (false,1), (true,1), (false,2), (true,1)]), ([(true,4), (false,6)],[(true,2), (false,1), (true,1), (false,1), (true,1)]), ([(true,2), (false,8)],[(false,2), (true,1), (false,3)]), ([(true,1), (false,8)],[(true,2), (false,3), (true,2)]), ([(true,2), (false,8)],[(true,1), (false,6)]), ([(true,2), (false,8)],[(false,1), (true,1), (false,4)]), ([(true,3), (false,7)],[(true,1), (false,3), (true,2)]), ([(true,3), (false,7)],[(true,3), (false,1), (true,2)]), ([(true,2), (false,8)],[(false,4), (true,1), (false,1)]), ([(true,1), (false,8)],[(true,1), (false,1), (true,1), (false,3), (true,1)]), ([(true,2), (false,8)],[(false,2), (true,1), (false,4)]), ([(true,2), (false,8)],[(false,3), (true,1), (false,2)]), ([(true,2), (false,8)],[(true,2), (false,3), (true,1)]), ([(true,3), (false,7)],[(true,3), (false,3)]), ([(true,1), (false,9)],[(true,1), (false,4), (true,1)]), ([(true,1), (false,8)],[(true,1), (false,3), (true,1), (false,1), (true,1)]), ([(true,2), (false,8)],[(false,4), (true,1), (false,2)]), ([(true,2), (false,8)],[(false,5), (true,1)]), ([(true,2), (false,8)],[(true,1), (false,2), (true,1), (false,1), (true,1)]), ([(true,3), (false,7)],[(true,2), (false,2), (true,1), (false,1)]), ([(true,1), (false,9)],[(false,2), (true,1), (false,2), (true,1)])]
def secondaryData : Array Bands := #[([(false,1), (true,5), (false,4)],[(true,2), (false,1), (true,2), (false,1)]), ([(false,1), (true,6), (false,2)],[(true,1), (false,1), (true,3), (false,2)]), ([(false,2), (true,5), (false,3)],[(true,6), (false,1)]), ([(false,1), (true,5), (false,4)],[(true,1), (false,1), (true,4)]), ([(false,2), (true,4), (false,4)],[(true,1), (false,1), (true,2), (false,2)]), ([(false,3), (true,3), (false,4)],[(false,1), (true,1), (false,1), (true,2), (false,1)]), ([(false,4), (true,2), (false,4)],[(false,2), (true,1), (false,1), (true,1), (false,1)]), ([(false,2), (true,4), (false,4)],[(true,2), (false,1), (true,3)]), ([(false,1), (true,6), (false,2)],[(false,2), (true,3), (false,2)]), ([(false,2), (true,5), (false,3)],[(false,1), (true,6)]), ([(false,2), (true,4), (false,4)],[(true,1), (false,1), (true,4)]), ([(false,3), (true,3), (false,4)],[(false,1), (true,3), (false,2)]), ([(false,3), (true,3), (false,4)],[(false,3), (true,1), (false,2)]), ([(false,2), (true,4), (false,4)],[(true,4), (false,1), (true,1)]), ([(false,1), (true,6), (false,2)],[(false,1), (true,1), (false,1), (true,3), (false,1)]), ([(false,2), (true,5), (false,3)],[(true,2), (false,1), (true,4)]), ([(false,2), (true,4), (false,4)],[(true,3), (false,1), (true,2)]), ([(false,2), (true,4), (false,4)],[(false,2), (true,3), (false,1)]), ([(false,3), (true,3), (false,4)],[(false,3), (true,3)]), ([(false,1), (true,5), (false,4)],[(false,1), (true,4), (false,1)]), ([(false,1), (true,6), (false,2)],[(false,1), (true,3), (false,1), (true,1), (false,1)]), ([(false,2), (true,5), (false,3)],[(true,4), (false,1), (true,2)]), ([(false,2), (true,4), (false,4)],[(true,5), (false,1)]), ([(false,2), (true,4), (false,4)],[(false,1), (true,2), (false,1), (true,1), (false,1)]), ([(false,3), (true,3), (false,4)],[(false,2), (true,2), (false,1), (true,1)])]
def data (s : Bool) (g : Fin 25) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 25) : Prop :=
  let i := source s g
  let k := size 404 i-literalTail i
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
    actualRunCap (size 404 (source false g)) (size 404 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 25,
    slots g*cap g-(404-size 404 g-size 404 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 25) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_25_26_80_band : GridSpan 25 26 80 (expected 25 26 80) := by
  have hr : expected 25 26 80 = 404 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 404 (source false g)) (size 404 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(404-size 404 g-size 404 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_25_26_80_band
end
end RectangularH3.Centered.FloorRoster.NewBand25_26_80
