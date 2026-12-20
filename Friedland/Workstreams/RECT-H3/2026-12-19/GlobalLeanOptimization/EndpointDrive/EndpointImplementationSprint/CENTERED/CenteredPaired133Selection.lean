import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand35_37_133
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 35) : Nat := (#[11, 11, 10, 12, 11, 11, 10, 12, 11, 11, 11, 12, 11, 11, 10, 12, 11, 11, 11, 12, 11, 11, 10, 12, 11, 11, 10, 12, 11, 11, 11, 12, 11, 11, 12] : Array Nat)[i.val]!
def literalMask (i : Fin 35) : Nat := (#[15665136, 15697916, 7802872, 33230840, 8062960, 8095740, 8196088, 33492976, 3999728, 16713724, 14618616, 33491952, 15599600, 12552184, 15667184, 32444400, 16386032, 7309304, 16650232, 33492944, 8259552, 8095736, 8062960, 33425392, 6162400, 16713720, 8259568, 31330288, 16386016, 14616568, 16453616, 32903152, 12552188, 16224248, 33492728] : Array Nat)[i.val]!
def literalDiff (i : Fin 35) : Nat := size 849 i + size 849 (succ i) - 37

def actualPlan : Plan 35 37 849 where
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
def slots (g : Fin 35) : Nat := 133-(size 849 g+size 849 (pred g))
def cap (g : Fin 35) : Nat := 37-size 849 g

private theorem hc : ∀ g : Fin 35, size 849 g + size 849 (pred g)≤133 := by decide +kernel
private abbrev Bs (g : Fin 35) := actualPlan.cyclicBanks (c:=133) ha hn hc g
private theorem hp : ∀ g, size 849 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 849 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,3), (false,10)],[(true,2), (false,4), (true,1), (false,4)]), ([(true,3), (false,5), (true,1), (false,4)],[(true,3), (false,9)]), ([(true,4), (false,9)],[(true,3), (false,4), (true,1), (false,3)]), ([(true,2), (false,11)],[(true,2), (false,5), (true,1), (false,3)]), ([(true,3), (false,11)],[(true,2), (false,3), (true,1), (false,3), (true,1)]), ([(true,3), (false,10)],[(true,3), (false,2), (true,1), (false,6)]), ([(true,4), (false,9)],[(true,3), (false,2), (true,1), (false,4), (true,1)]), ([(true,2), (false,11)],[(true,2), (false,3), (true,1), (false,4), (true,1)]), ([(true,3), (false,11)],[(true,2), (false,1), (true,1), (false,5), (true,1)]), ([(true,4), (false,9)],[(true,3), (false,9)]), ([(true,4), (false,9)],[(true,3), (false,1), (true,1), (false,4), (true,2)]), ([(true,2), (false,11)],[(true,3), (false,8)]), ([(true,3), (false,10)],[(true,3), (false,5), (true,1), (false,2)]), ([(true,4), (false,6), (true,1), (false,2)],[(true,3), (false,9)]), ([(true,4), (false,9)],[(true,4), (false,3), (true,1), (false,3)]), ([(true,3), (false,10)],[(true,2), (false,7), (true,1), (false,1)]), ([(true,4), (false,10)],[(true,2), (false,4), (true,1), (false,3)]), ([(true,4), (false,9)],[(true,3), (false,4), (true,1), (false,4)]), ([(true,4), (false,9)],[(true,4), (false,1), (true,1), (false,5)]), ([(true,3), (false,10)],[(true,2), (false,5), (true,1), (false,2), (true,1)]), ([(true,3), (false,10)],[(true,4), (false,7)]), ([(true,4), (false,1), (true,1), (false,7)],[(true,3), (false,9)]), ([(true,5), (false,8)],[(true,4), (false,6), (true,1)]), ([(true,3), (false,10)],[(true,2), (false,3), (true,1), (false,4), (true,1)]), ([(true,4), (false,7), (true,1), (false,2)],[(true,2), (false,2), (true,1), (false,4), (true,1)]), ([(true,4), (false,7), (true,1), (false,1)],[(true,4), (false,8)]), ([(true,5), (false,8)],[(true,4), (false,4), (true,1), (false,1), (true,1)]), ([(true,3), (false,10)],[(true,3), (false,8)]), ([(true,4), (false,7), (true,1), (false,2)],[(true,3), (false,6), (true,1)]), ([(true,4), (false,9)],[(true,4), (false,4), (true,1), (false,3)]), ([(true,5), (false,8)],[(true,4), (false,1), (true,1), (false,5)]), ([(true,3), (false,10)],[(true,3), (false,5), (true,1), (false,2)]), ([(true,4), (false,9)],[(true,3), (false,2), (true,1), (false,5)]), ([(true,4), (false,9)],[(true,4), (false,2), (true,1), (false,5)]), ([(true,2), (false,11)],[(true,2), (false,7), (true,1), (false,1)])]
def secondaryData : Array Bands := #[([(false,2), (true,9), (false,2)],[(false,2), (true,7), (false,1), (true,1)]), ([(false,3), (true,9), (false,1)],[(false,2), (true,4), (false,1), (true,4)]), ([(false,3), (true,5), (false,1), (true,3), (false,1)],[(false,3), (true,9)]), ([(false,4), (true,7), (false,2)],[(false,3), (true,4), (false,1), (true,3)]), ([(false,2), (true,9), (false,2)],[(false,2), (true,5), (false,1), (true,3)]), ([(false,3), (true,9), (false,2)],[(false,2), (true,3), (false,1), (true,3), (false,1)]), ([(false,3), (true,9), (false,1)],[(false,3), (true,2), (false,1), (true,6)]), ([(false,4), (true,7), (false,2)],[(false,3), (true,2), (false,1), (true,4), (false,1)]), ([(false,2), (true,9), (false,2)],[(false,2), (true,3), (false,1), (true,4), (false,1)]), ([(false,3), (true,9), (false,2)],[(false,2), (true,1), (false,1), (true,5), (false,1)]), ([(false,4), (true,8), (false,1)],[(false,3), (true,9)]), ([(false,4), (true,7), (false,2)],[(false,3), (true,1), (false,1), (true,4), (false,2)]), ([(false,2), (true,9), (false,2)],[(false,3), (true,8)]), ([(false,3), (true,9), (false,1)],[(false,3), (true,5), (false,1), (true,2)]), ([(false,4), (true,6), (false,1), (true,1), (false,1)],[(false,3), (true,9)]), ([(false,4), (true,7), (false,2)],[(false,4), (true,3), (false,1), (true,3)]), ([(false,3), (true,8), (false,2)],[(false,2), (true,7), (false,1), (true,1)]), ([(false,4), (true,8), (false,2)],[(false,2), (true,4), (false,1), (true,3)]), ([(false,4), (true,8), (false,1)],[(false,3), (true,4), (false,1), (true,4)]), ([(false,4), (true,7), (false,2)],[(false,4), (true,1), (false,1), (true,5)]), ([(false,3), (true,8), (false,2)],[(false,2), (true,5), (false,1), (true,2), (false,1)]), ([(false,3), (true,9), (false,1)],[(false,4), (true,7)]), ([(false,4), (true,1), (false,1), (true,6), (false,1)],[(false,3), (true,9)]), ([(false,5), (true,6), (false,2)],[(false,4), (true,6), (false,1)]), ([(false,3), (true,8), (false,2)],[(false,2), (true,3), (false,1), (true,4), (false,1)]), ([(false,4), (true,7), (false,3)],[(false,2), (true,2), (false,1), (true,4), (false,1)]), ([(false,4), (true,7), (false,2)],[(false,4), (true,8)]), ([(false,5), (true,6), (false,2)],[(false,4), (true,4), (false,1), (true,1), (false,1)]), ([(false,3), (true,8), (false,2)],[(false,3), (true,8)]), ([(false,4), (true,7), (false,3)],[(false,3), (true,6), (false,1)]), ([(false,4), (true,8), (false,1)],[(false,4), (true,4), (false,1), (true,3)]), ([(false,5), (true,6), (false,2)],[(false,4), (true,1), (false,1), (true,5)]), ([(false,3), (true,8), (false,2)],[(false,3), (true,5), (false,1), (true,2)]), ([(false,4), (true,8), (false,1)],[(false,3), (true,2), (false,1), (true,5)]), ([(false,4), (true,8), (false,1)],[(false,4), (true,2), (false,1), (true,5)])]
def data (s : Bool) (g : Fin 35) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 35) : Prop :=
  let i := source s g
  let k := size 849 i-literalTail i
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
    actualRunCap (size 849 (source false g)) (size 849 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 35,
    slots g*cap g-(849-size 849 g-size 849 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 35) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_35_37_133_band : GridSpan 35 37 133 (expected 35 37 133) := by
  have hr : expected 35 37 133 = 849 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 849 (source false g)) (size 849 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(849-size 849 g-size 849 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_35_37_133_band
end
end RectangularH3.Centered.FloorRoster.NewBand35_37_133
