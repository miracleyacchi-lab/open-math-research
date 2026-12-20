import CenteredPairedBandHelpers
namespace RectangularH3.Centered.FloorRoster.NewBand41_58_166
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 41) : Nat := (#[15, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15, 16, 15] : Array Nat)[i.val]!
def literalMask (i : Fin 41) : Nat := (#[30031249344, 137405423552, 34082947040, 137405448128, 137388654560, 34191998912, 137338322880, 17154736096, 137271246784, 137422192576, 25736281984, 137405415296, 68165861344, 120225595264, 137287991232, 68551737216, 137405431168, 34326216672, 137405463424, 120225562560, 67637379040, 103062503296, 137422208480, 68149084096, 136868560832, 34317828064, 136331722688, 103045693408, 34326216576, 103012138944, 30048026592, 137405464448, 136348467136, 33252474752, 136331689856, 34208776160, 135257980800, 137422208896, 25761447904, 137422241600, 137422204896] : Array Nat)[i.val]!
def literalDiff (i : Fin 41) : Nat := size 1501 i + size 1501 (succ i) - 58

def actualPlan : Plan 41 58 1501 where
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

private theorem ha : 4 ≤ 41 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 41) : Fin 41 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 41) : Fin 41 := reverse g ⟨0,by decide⟩
def slots (g : Fin 41) : Nat := 166-(size 1501 g+size 1501 (pred g))
def cap (g : Fin 41) : Nat := 58-size 1501 g

private theorem hc : ∀ g : Fin 41, size 1501 g + size 1501 (pred g)≤166 := by decide +kernel
private abbrev Bs (g : Fin 41) := actualPlan.cyclicBanks (c:=166) ha hn hc g
private theorem hp : ∀ g, size 1501 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1501 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,6), (false,1), (true,1), (false,13)],[(true,3), (false,13)]), ([(true,5), (false,7), (true,1), (false,9)],[(true,2), (false,13)]), ([(true,6), (false,15)],[(true,4), (false,7), (true,1), (false,2), (true,1)]), ([(true,6), (false,7), (true,1), (false,8)],[(true,3), (false,12)]), ([(true,5), (false,16)],[(true,2), (false,5), (true,1), (false,6), (true,1)]), ([(true,6), (false,8), (true,1), (false,6)],[(true,4), (false,12)]), ([(true,5), (false,17)],[(true,2), (false,1), (true,1), (false,11)]), ([(true,6), (false,15)],[(true,4), (false,2), (true,1), (false,7), (true,1)]), ([(true,6), (false,16)],[(true,3), (false,1), (true,1), (false,10)]), ([(true,5), (false,16)],[(true,2), (false,1), (true,1), (false,9), (true,2)]), ([(true,6), (false,15)],[(true,4), (false,2), (true,1), (false,9)]), ([(true,6), (false,8), (true,1), (false,7)],[(true,2), (false,13)]), ([(true,7), (false,14)],[(true,4), (false,8), (true,1), (false,1), (true,1)]), ([(true,7), (false,7), (true,1), (false,7)],[(true,3), (false,12)]), ([(true,5), (false,16)],[(true,3), (false,5), (true,1), (false,6)]), ([(true,7), (false,14)],[(true,4), (false,9), (true,1), (false,2)]), ([(true,6), (false,16)],[(true,2), (false,3), (true,1), (false,9)]), ([(true,7), (false,14)],[(true,4), (false,2), (true,1), (false,8)]), ([(true,7), (false,2), (true,1), (false,12)],[(true,3), (false,12)]), ([(true,5), (false,16)],[(true,4), (false,10), (true,1)]), ([(true,7), (false,3), (true,1), (false,10)],[(true,4), (false,12)]), ([(true,6), (false,16)],[(true,3), (false,9), (true,1), (false,2)]), ([(true,5), (false,16)],[(true,2), (false,7), (true,1), (false,5)]), ([(true,7), (false,14)],[(true,3), (false,11), (true,1), (false,1)]), ([(true,5), (false,4), (true,1), (false,12)],[(true,2), (false,13)]), ([(true,6), (false,15)],[(true,4), (false,4), (true,1), (false,6)]), ([(true,6), (false,16)],[(true,3), (false,4), (true,1), (false,7)]), ([(true,5), (false,16)],[(true,2), (false,2), (true,1), (false,9), (true,1)]), ([(true,6), (false,15)],[(true,4), (false,5), (true,1), (false,6)]), ([(true,5), (false,17)],[(true,3), (false,10), (true,1), (false,1)]), ([(true,7), (false,14)],[(true,4), (false,10), (true,1)]), ([(true,6), (false,16)],[(true,4), (false,9), (true,1), (false,1)]), ([(true,5), (false,16)],[(true,3), (false,8), (true,1), (false,2), (true,1)]), ([(true,7), (false,14)],[(true,4), (false,12)]), ([(true,6), (false,16)],[(true,2), (false,6), (true,1), (false,6)]), ([(true,7), (false,14)],[(true,4), (false,5), (true,1), (false,4), (true,1)]), ([(true,7), (false,15)],[(true,3), (false,5), (true,1), (false,6)]), ([(true,5), (false,16)],[(true,3), (false,3), (true,1), (false,7), (true,1)]), ([(true,7), (false,14)],[(true,4), (false,6), (true,1), (false,5)]), ([(true,7), (false,15)],[(true,2), (false,13)]), ([(true,5), (false,16)],[(true,2), (false,10), (true,1), (false,1), (true,1)])]
def secondaryData : Array Bands := #[([(false,5), (true,10), (false,6)],[(false,2), (true,10), (false,1), (true,1), (false,1)]), ([(false,6), (true,1), (false,1), (true,8), (false,5)],[(false,3), (true,13)]), ([(false,5), (true,7), (false,1), (true,2), (false,7)],[(false,2), (true,13)]), ([(false,6), (true,9), (false,6)],[(false,4), (true,7), (false,1), (true,2), (false,1)]), ([(false,6), (true,7), (false,1), (true,1), (false,7)],[(false,3), (true,12)]), ([(false,5), (true,10), (false,6)],[(false,2), (true,5), (false,1), (true,6), (false,1)]), ([(false,6), (true,8), (false,1), (true,1), (false,5)],[(false,4), (true,12)]), ([(false,5), (true,10), (false,7)],[(false,2), (true,1), (false,1), (true,11)]), ([(false,6), (true,9), (false,6)],[(false,4), (true,2), (false,1), (true,7), (false,1)]), ([(false,6), (true,9), (false,7)],[(false,3), (true,1), (false,1), (true,10)]), ([(false,5), (true,10), (false,6)],[(false,2), (true,1), (false,1), (true,9), (false,2)]), ([(false,6), (true,10), (false,5)],[(false,4), (true,2), (false,1), (true,9)]), ([(false,6), (true,8), (false,8)],[(false,2), (true,13)]), ([(false,7), (true,8), (false,6)],[(false,4), (true,8), (false,1), (true,1), (false,1)]), ([(false,7), (true,7), (false,8)],[(false,3), (true,12)]), ([(false,5), (true,10), (false,6)],[(false,3), (true,5), (false,1), (true,6)]), ([(false,7), (true,9), (false,5)],[(false,4), (true,9), (false,1), (true,2)]), ([(false,6), (true,9), (false,7)],[(false,2), (true,3), (false,1), (true,9)]), ([(false,7), (true,8), (false,6)],[(false,4), (true,2), (false,1), (true,8)]), ([(false,7), (true,2), (false,1), (true,5), (false,7)],[(false,3), (true,12)]), ([(false,5), (true,10), (false,6)],[(false,4), (true,10), (false,1)]), ([(false,7), (true,3), (false,1), (true,5), (false,5)],[(false,4), (true,12)]), ([(false,6), (true,9), (false,7)],[(false,3), (true,9), (false,1), (true,2)]), ([(false,5), (true,10), (false,6)],[(false,2), (true,7), (false,1), (true,5)]), ([(false,7), (true,9), (false,5)],[(false,3), (true,11), (false,1), (true,1)]), ([(false,5), (true,4), (false,1), (true,5), (false,7)],[(false,2), (true,13)]), ([(false,6), (true,9), (false,6)],[(false,4), (true,4), (false,1), (true,6)]), ([(false,6), (true,9), (false,7)],[(false,3), (true,4), (false,1), (true,7)]), ([(false,5), (true,10), (false,6)],[(false,2), (true,2), (false,1), (true,9), (false,1)]), ([(false,6), (true,10), (false,5)],[(false,4), (true,5), (false,1), (true,6)]), ([(false,5), (true,10), (false,7)],[(false,3), (true,10), (false,1), (true,1)]), ([(false,7), (true,8), (false,6)],[(false,4), (true,10), (false,1)]), ([(false,6), (true,9), (false,7)],[(false,4), (true,9), (false,1), (true,1)]), ([(false,5), (true,10), (false,6)],[(false,3), (true,8), (false,1), (true,2), (false,1)]), ([(false,7), (true,9), (false,5)],[(false,4), (true,12)]), ([(false,6), (true,9), (false,7)],[(false,2), (true,6), (false,1), (true,6)]), ([(false,7), (true,8), (false,6)],[(false,4), (true,5), (false,1), (true,4), (false,1)]), ([(false,7), (true,8), (false,7)],[(false,3), (true,5), (false,1), (true,6)]), ([(false,5), (true,10), (false,6)],[(false,3), (true,3), (false,1), (true,7), (false,1)]), ([(false,7), (true,9), (false,5)],[(false,4), (true,6), (false,1), (true,5)]), ([(false,7), (true,8), (false,7)],[(false,2), (true,13)])]
def data (s : Bool) (g : Fin 41) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 41) : Prop :=
  let i := source s g
  let k := size 1501 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 41) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 41, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 41, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 41) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 41) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 41,
    actualRunCap (size 1501 (source false g)) (size 1501 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 41,
    slots g*cap g-(1501-size 1501 g-size 1501 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 41) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_41_58_166_band : GridSpan 41 58 166 (expected 41 58 166) := by
  have hr : expected 41 58 166 = 1501 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1501 (source false g)) (size 1501 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1501-size 1501 g-size 1501 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_41_58_166_band
end
end RectangularH3.Centered.FloorRoster.NewBand41_58_166
