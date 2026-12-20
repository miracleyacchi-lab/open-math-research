import CenteredPairedBandHelpers
namespace RectangularH3.Centered.FloorRoster.NewBand41_43_138
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 41) : Nat := (#[10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10] : Array Nat)[i.val]!
def literalMask (i : Fin 41) : Nat := (#[30409664, 99616512, 131073920, 133170048, 98568128, 133171008, 124782528, 99616704, 132646848, 129501120, 116918208, 133695424, 133695328, 133694944, 100141024, 133957568, 133957472, 125568992, 100403168, 133957584, 133957488, 133957104, 100403184, 134088672, 134088624, 129894384, 117311472, 66979824, 134088664, 134088568, 125700088, 100534264, 134154224, 133629944, 132057080, 125765624, 100534268, 134154228, 134154204, 131860448, 133694144] : Array Nat)[i.val]!
def literalDiff (i : Fin 41) : Nat := size 1106 i + size 1106 (succ i) - 43

def actualPlan : Plan 41 43 1106 where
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
def slots (g : Fin 41) : Nat := 138-(size 1106 g+size 1106 (pred g))
def cap (g : Fin 41) : Nat := 43-size 1106 g

private theorem hc : ∀ g : Fin 41, size 1106 g + size 1106 (pred g)≤138 := by decide +kernel
private abbrev Bs (g : Fin 41) := actualPlan.cyclicBanks (c:=138) ha hn hc g
private theorem hp : ∀ g, size 1106 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1106 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,5), (false,11)],[(true,2), (false,3), (true,1), (false,5)]), ([(true,6), (false,2), (true,1), (false,8)],[(true,2), (false,8)]), ([(true,6), (false,10)],[(true,4), (false,1), (true,1), (false,3), (true,1)]), ([(true,8), (false,8)],[(true,4), (false,5), (true,1), (false,1)]), ([(true,7), (false,9)],[(true,4), (false,1), (true,1), (false,5)]), ([(true,7), (false,3), (true,1), (false,5)],[(true,4), (false,7)]), ([(true,6), (false,10)],[(true,5), (false,4), (true,1), (false,1)]), ([(true,6), (false,1), (true,1), (false,8)],[(true,4), (false,7)]), ([(true,6), (false,10)],[(true,4), (false,3), (true,1), (false,3)]), ([(true,6), (false,10)],[(true,4), (false,5), (true,1), (false,1)]), ([(true,6), (false,10)],[(true,3), (false,1), (true,1), (false,6)]), ([(true,6), (false,10)],[(true,3), (false,3), (true,1), (false,4)]), ([(true,6), (false,10)],[(true,3), (false,5), (true,1), (false,2)]), ([(true,6), (false,10)],[(true,3), (false,8)]), ([(true,5), (false,2), (true,1), (false,8)],[(true,3), (false,8)]), ([(true,5), (false,4), (true,1), (false,6)],[(true,3), (false,8)]), ([(true,5), (false,11)],[(true,3), (false,6), (true,1), (false,1)]), ([(true,6), (false,10)],[(true,2), (false,9)]), ([(true,5), (false,2), (true,1), (false,8)],[(true,2), (false,9)]), ([(true,5), (false,11)],[(true,2), (false,5), (true,1), (false,3)]), ([(true,5), (false,11)],[(true,2), (false,7), (true,1), (false,1)]), ([(true,4), (false,1), (true,1), (false,10)],[(true,2), (false,9)]), ([(true,4), (false,3), (true,1), (false,8)],[(true,2), (false,9)]), ([(true,4), (false,5), (true,1), (false,6)],[(true,2), (false,9)]), ([(true,4), (false,12)],[(true,2), (false,7), (true,1), (false,1)]), ([(true,5), (false,11)],[(true,1), (false,10)]), ([(true,4), (false,2), (true,1), (false,9)],[(true,1), (false,10)]), ([(true,4), (false,12)],[(true,1), (false,5), (true,1), (false,4)]), ([(true,4), (false,12)],[(true,1), (false,7), (true,1), (false,2)]), ([(true,4), (false,12)],[(true,1), (false,9), (true,1)]), ([(true,3), (false,2), (true,1), (false,10)],[(true,1), (false,10)]), ([(true,3), (false,4), (true,1), (false,8)],[(true,1), (false,10)]), ([(true,3), (false,13)],[(true,1), (false,6), (true,1), (false,3)]), ([(true,3), (false,13)],[(true,1), (false,8), (true,1), (false,1)]), ([(true,4), (false,12)],[(false,11)]), ([(true,3), (false,13)],[(false,3), (true,1), (false,7)]), ([(true,3), (false,13)],[(false,5), (true,1), (false,5)]), ([(true,3), (false,13)],[(false,7), (true,1), (false,3)]), ([(true,2), (false,14)],[(true,1), (false,8), (true,1), (false,1)]), ([(true,2), (false,1), (true,1), (false,12)],[(false,11)]), ([(true,2), (false,3), (true,1), (false,10)],[(false,11)])]
def secondaryData : Array Bands := #[([(false,2), (true,3), (false,1), (true,5), (false,5)],[(true,11)]), ([(false,5), (true,6), (false,5)],[(false,2), (true,3), (false,1), (true,5)]), ([(false,6), (true,2), (false,1), (true,1), (false,7)],[(false,2), (true,8)]), ([(false,6), (true,4), (false,6)],[(false,4), (true,1), (false,1), (true,3), (false,1)]), ([(false,8), (true,3), (false,5)],[(false,4), (true,5), (false,1), (true,1)]), ([(false,7), (true,4), (false,5)],[(false,4), (true,1), (false,1), (true,5)]), ([(false,7), (true,3), (false,6)],[(false,4), (true,7)]), ([(false,6), (true,5), (false,5)],[(false,5), (true,4), (false,1), (true,1)]), ([(false,6), (true,1), (false,1), (true,3), (false,5)],[(false,4), (true,7)]), ([(false,6), (true,5), (false,5)],[(false,4), (true,3), (false,1), (true,3)]), ([(false,6), (true,5), (false,5)],[(false,4), (true,5), (false,1), (true,1)]), ([(false,6), (true,5), (false,5)],[(false,3), (true,1), (false,1), (true,6)]), ([(false,6), (true,5), (false,5)],[(false,3), (true,3), (false,1), (true,4)]), ([(false,6), (true,5), (false,5)],[(false,3), (true,5), (false,1), (true,2)]), ([(false,6), (true,5), (false,5)],[(false,3), (true,8)]), ([(false,5), (true,2), (false,1), (true,3), (false,5)],[(false,3), (true,8)]), ([(false,5), (true,4), (false,1), (true,1), (false,5)],[(false,3), (true,8)]), ([(false,5), (true,6), (false,5)],[(false,3), (true,6), (false,1), (true,1)]), ([(false,6), (true,5), (false,5)],[(false,2), (true,9)]), ([(false,5), (true,2), (false,1), (true,3), (false,5)],[(false,2), (true,9)]), ([(false,5), (true,6), (false,5)],[(false,2), (true,5), (false,1), (true,3)]), ([(false,5), (true,6), (false,5)],[(false,2), (true,7), (false,1), (true,1)]), ([(false,4), (true,1), (false,1), (true,5), (false,5)],[(false,2), (true,9)]), ([(false,4), (true,3), (false,1), (true,3), (false,5)],[(false,2), (true,9)]), ([(false,4), (true,5), (false,1), (true,1), (false,5)],[(false,2), (true,9)]), ([(false,4), (true,7), (false,5)],[(false,2), (true,7), (false,1), (true,1)]), ([(false,5), (true,6), (false,5)],[(false,1), (true,10)]), ([(false,4), (true,2), (false,1), (true,4), (false,5)],[(false,1), (true,10)]), ([(false,4), (true,7), (false,5)],[(false,1), (true,5), (false,1), (true,4)]), ([(false,4), (true,7), (false,5)],[(false,1), (true,7), (false,1), (true,2)]), ([(false,4), (true,7), (false,5)],[(false,1), (true,9), (false,1)]), ([(false,3), (true,2), (false,1), (true,5), (false,5)],[(false,1), (true,10)]), ([(false,3), (true,4), (false,1), (true,3), (false,5)],[(false,1), (true,10)]), ([(false,3), (true,8), (false,5)],[(false,1), (true,6), (false,1), (true,3)]), ([(false,3), (true,8), (false,5)],[(false,1), (true,8), (false,1), (true,1)]), ([(false,4), (true,7), (false,5)],[(true,11)]), ([(false,3), (true,8), (false,5)],[(true,3), (false,1), (true,7)]), ([(false,3), (true,8), (false,5)],[(true,5), (false,1), (true,5)]), ([(false,3), (true,8), (false,5)],[(true,7), (false,1), (true,3)]), ([(false,2), (true,9), (false,5)],[(false,1), (true,8), (false,1), (true,1)]), ([(false,2), (true,1), (false,1), (true,7), (false,5)],[(true,11)])]
def data (s : Bool) (g : Fin 41) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 41) : Prop :=
  let i := source s g
  let k := size 1106 i-literalTail i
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
    actualRunCap (size 1106 (source false g)) (size 1106 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 41,
    slots g*cap g-(1106-size 1106 g-size 1106 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 41) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_41_43_138_band : GridSpan 41 43 138 (expected 41 43 138) := by
  have hr : expected 41 43 138 = 1106 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1106 (source false g)) (size 1106 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1106-size 1106 g-size 1106 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_41_43_138_band
end
end RectangularH3.Centered.FloorRoster.NewBand41_43_138
