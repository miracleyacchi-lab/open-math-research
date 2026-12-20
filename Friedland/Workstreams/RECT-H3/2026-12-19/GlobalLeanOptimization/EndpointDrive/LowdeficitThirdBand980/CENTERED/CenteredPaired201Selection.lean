import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand26_103_201
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 26) : Nat := (#[23, 23, 23, 23, 23, 24, 24, 23, 23, 23, 23, 24, 24, 23, 23, 23, 23, 23, 24, 24, 23, 23, 23, 23, 24, 24] : Array Nat)[i.val]!
def literalMask (i : Fin 26) : Nat := (#[9223350046630607872, 9223363240770140160, 8646902488466714624, 4539610832211800064, 9222800290816718848, 9223367638824908800, 9223363240778528768, 9223367638812456960, 9223363240769615872, 9223363240770072576, 2305834213129058304, 8070446134218192896, 9205348842269047808, 9223350046630607872, 9223363240770140160, 8646902488466714624, 4539610832211800064, 9222800290816718848, 9223367638824908800, 9223363240778528768, 9223367638812456960, 9223363240769615872, 9223363240770072576, 2305834213129058304, 8070446134218192896, 9205348842269047808] : Array Nat)[i.val]!
def literalDiff (i : Fin 26) : Nat := size 1642 i + size 1642 (succ i) - 103

def actualPlan : Plan 26 103 1642 where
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

private theorem ha : 4 ≤ 26 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 26) : Fin 26 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 26) : Fin 26 := reverse g ⟨0,by decide⟩
def slots (g : Fin 26) : Nat := 201-(size 1642 g+size 1642 (pred g))
def cap (g : Fin 26) : Nat := 103-size 1642 g

private theorem hc : ∀ g : Fin 26, size 1642 g + size 1642 (pred g)≤201 := by decide +kernel
private abbrev Bs (g : Fin 26) := actualPlan.cyclicBanks (c:=201) ha hn hc g
private theorem hp : ∀ g, size 1642 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1642 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,11), (false,28)],[(true,3), (false,18), (true,1), (false,2)]), ([(true,10), (false,30)],[(true,3), (false,11), (true,1), (false,8), (true,1)]), ([(true,10), (false,30)],[(true,2), (false,2), (true,1), (false,18)]), ([(true,11), (false,29)],[(true,3), (false,20)]), ([(true,12), (false,28)],[(true,3), (false,16), (true,1), (false,3)]), ([(true,12), (false,28)],[(true,4), (false,12), (true,1), (false,5), (true,1)]), ([(true,11), (false,29)],[(true,3), (false,6), (true,1), (false,13)]), ([(true,11), (false,6), (true,1), (false,21)],[(true,3), (false,21)]), ([(true,11), (false,29)],[(true,3), (false,20), (true,1)]), ([(true,11), (false,11), (true,1), (false,17)],[(true,2), (false,21)]), ([(true,11), (false,8), (true,1), (false,20)],[(true,3), (false,20)]), ([(true,12), (false,4), (true,1), (false,23)],[(true,3), (false,20)]), ([(true,11), (false,29)],[(true,3), (false,18), (true,2)]), ([(true,11), (false,28)],[(true,3), (false,18), (true,1), (false,2)]), ([(true,10), (false,30)],[(true,3), (false,11), (true,1), (false,8), (true,1)]), ([(true,10), (false,30)],[(true,2), (false,2), (true,1), (false,18)]), ([(true,11), (false,29)],[(true,3), (false,20)]), ([(true,12), (false,28)],[(true,3), (false,16), (true,1), (false,3)]), ([(true,12), (false,28)],[(true,4), (false,12), (true,1), (false,5), (true,1)]), ([(true,11), (false,29)],[(true,3), (false,6), (true,1), (false,13)]), ([(true,11), (false,6), (true,1), (false,21)],[(true,3), (false,21)]), ([(true,11), (false,29)],[(true,3), (false,20), (true,1)]), ([(true,11), (false,11), (true,1), (false,17)],[(true,2), (false,21)]), ([(true,11), (false,8), (true,1), (false,20)],[(true,3), (false,20)]), ([(true,12), (false,4), (true,1), (false,23)],[(true,3), (false,20)]), ([(true,11), (false,29)],[(true,3), (false,18), (true,2)])]
def secondaryData : Array Bands := #[([(false,11), (true,12), (false,17)],[(false,3), (true,18), (false,2)]), ([(false,11), (true,13), (false,15)],[(false,3), (true,18), (false,1), (true,2)]), ([(false,10), (true,14), (false,16)],[(false,3), (true,11), (false,1), (true,8), (false,1)]), ([(false,10), (true,13), (false,17)],[(false,2), (true,2), (false,1), (true,18)]), ([(false,11), (true,12), (false,17)],[(false,3), (true,20)]), ([(false,12), (true,11), (false,17)],[(false,3), (true,16), (false,1), (true,3)]), ([(false,12), (true,11), (false,17)],[(false,4), (true,12), (false,1), (true,5), (false,1)]), ([(false,11), (true,12), (false,17)],[(false,3), (true,6), (false,1), (true,13)]), ([(false,11), (true,6), (false,1), (true,6), (false,15)],[(false,3), (true,21)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,20), (false,1)]), ([(false,11), (true,11), (false,18)],[(false,2), (true,21)]), ([(false,11), (true,8), (false,1), (true,3), (false,17)],[(false,3), (true,20)]), ([(false,12), (true,4), (false,1), (true,6), (false,17)],[(false,3), (true,20)]), ([(false,11), (true,12), (false,17)],[(false,3), (true,18), (false,2)]), ([(false,11), (true,13), (false,15)],[(false,3), (true,18), (false,1), (true,2)]), ([(false,10), (true,14), (false,16)],[(false,3), (true,11), (false,1), (true,8), (false,1)]), ([(false,10), (true,13), (false,17)],[(false,2), (true,2), (false,1), (true,18)]), ([(false,11), (true,12), (false,17)],[(false,3), (true,20)]), ([(false,12), (true,11), (false,17)],[(false,3), (true,16), (false,1), (true,3)]), ([(false,12), (true,11), (false,17)],[(false,4), (true,12), (false,1), (true,5), (false,1)]), ([(false,11), (true,12), (false,17)],[(false,3), (true,6), (false,1), (true,13)]), ([(false,11), (true,6), (false,1), (true,6), (false,15)],[(false,3), (true,21)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,20), (false,1)]), ([(false,11), (true,11), (false,18)],[(false,2), (true,21)]), ([(false,11), (true,8), (false,1), (true,3), (false,17)],[(false,3), (true,20)]), ([(false,12), (true,4), (false,1), (true,6), (false,17)],[(false,3), (true,20)])]
def data (s : Bool) (g : Fin 26) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 26) : Prop :=
  let i := source s g
  let k := size 1642 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 26) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 26, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 26, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 26) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 26) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 26,
    actualRunCap (size 1642 (source false g)) (size 1642 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 26,
    slots g*cap g-(1642-size 1642 g-size 1642 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 26) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_26_103_201_band : GridSpan 26 103 201 (expected 26 103 201) := by
  have hr : expected 26 103 201 = 1642 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1642 (source false g)) (size 1642 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1642-size 1642 g-size 1642 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_26_103_201_band
end
end RectangularH3.Centered.FloorRoster.NewBand26_103_201
