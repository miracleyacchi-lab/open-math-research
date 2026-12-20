import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand40_59_164
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 40) : Nat := (#[15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16] : Array Nat)[i.val]!
def literalMask (i : Fin 40) : Nat := (#[51531251680, 137397043168, 137422204896, 103062470592, 137422208704, 135257948096, 34326216576, 137405431424, 137371875200, 137371860736, 34225553152, 68685955008, 137422240736, 136885370848, 137162162144, 128832274400, 137388654560, 137422206912, 51506085824, 137405431616, 136868560768, 137371860864, 103012138752, 137237659392, 137422208704, 135274758112, 133127274464, 137430593504, 68702732256, 137422208480, 137422192576, 137405431744, 137136996288, 133110464384, 103012138880, 137237659520, 137371875072, 136885338048, 120242372576, 257681326048] : Array Nat)[i.val]!
def literalDiff (i : Fin 40) : Nat := size 1483 i + size 1483 (succ i) - 59

def actualPlan : Plan 40 59 1483 where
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

private theorem ha : 4 ≤ 40 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 40) : Fin 40 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 40) : Fin 40 := reverse g ⟨0,by decide⟩
def slots (g : Fin 40) : Nat := 164-(size 1483 g+size 1483 (pred g))
def cap (g : Fin 40) : Nat := 59-size 1483 g

private theorem hc : ∀ g : Fin 40, size 1483 g + size 1483 (pred g)≤164 := by decide +kernel
private abbrev Bs (g : Fin 40) := actualPlan.cyclicBanks (c:=164) ha hn hc g
private theorem hp : ∀ g, size 1483 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1483 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,5), (false,16)],[(true,3), (false,10), (true,1), (false,2)]), ([(true,5), (false,17)],[(true,2), (false,10), (true,1), (false,3)]), ([(true,5), (false,17)],[(true,1), (false,11), (true,1), (false,1), (true,1)]), ([(true,5), (false,17)],[(true,1), (false,2), (true,1), (false,11)]), ([(true,5), (false,7), (true,1), (false,9)],[(true,2), (false,13)]), ([(true,6), (false,16)],[(true,2), (false,11), (true,1), (false,1)]), ([(true,6), (false,2), (true,1), (false,13)],[(true,2), (false,13)]), ([(true,6), (false,16)],[(true,3), (false,6), (true,1), (false,5)]), ([(true,7), (false,15)],[(true,3), (false,10), (true,2)]), ([(true,7), (false,1), (true,1), (false,13)],[(true,3), (false,12)]), ([(true,7), (false,4), (true,1), (false,10)],[(true,4), (false,11)]), ([(true,8), (false,6), (true,1), (false,7)],[(true,4), (false,11)]), ([(true,8), (false,14)],[(true,5), (false,8), (true,2)]), ([(true,6), (false,16)],[(true,3), (false,11), (true,1)]), ([(true,5), (false,5), (true,1), (false,10)],[(true,3), (false,13)]), ([(true,5), (false,17)],[(true,2), (false,5), (true,1), (false,7), (true,1)]), ([(true,5), (false,17)],[(true,1), (false,5), (true,1), (false,8)]), ([(true,5), (false,17)],[(true,2), (false,9), (true,1), (false,3)]), ([(true,5), (false,17)],[(true,2), (false,1), (true,1), (false,11)]), ([(true,6), (false,5), (true,1), (false,10)],[(true,2), (false,13)]), ([(true,6), (false,16)],[(true,3), (false,9), (true,1), (false,1), (true,1)]), ([(true,6), (false,1), (true,1), (false,14)],[(true,3), (false,12)]), ([(true,7), (false,15)],[(true,3), (false,4), (true,1), (false,7)]), ([(true,7), (false,7), (true,1), (false,7)],[(true,4), (false,11)]), ([(true,8), (false,14)],[(true,4), (false,9), (true,1), (false,1)]), ([(true,8), (false,14)],[(true,4), (false,1), (true,1), (false,9)]), ([(true,6), (false,2), (true,1), (false,13)],[(true,2), (false,13)]), ([(true,5), (false,16)],[(true,3), (false,7), (true,1), (false,5)]), ([(true,5), (false,17)],[(true,2), (false,8), (true,1), (false,4), (true,1)]), ([(true,5), (false,7), (true,1), (false,9)],[(true,1), (false,14)]), ([(true,5), (false,17)],[(true,2), (false,12), (true,1)]), ([(true,5), (false,4), (true,1), (false,12)],[(true,2), (false,13)]), ([(true,6), (false,8), (true,1), (false,7)],[(true,2), (false,13)]), ([(true,6), (false,16)],[(true,3), (false,12)]), ([(true,6), (false,16)],[(true,3), (false,3), (true,1), (false,8)]), ([(true,7), (false,15)],[(true,3), (false,7), (true,1), (false,4)]), ([(true,7), (false,15)],[(true,4), (false,9), (true,1), (false,1)]), ([(true,7), (false,15)],[(true,4), (false,1), (true,1), (false,9)]), ([(true,8), (false,3), (true,1), (false,10)],[(true,4), (false,11)]), ([(true,6), (false,16)],[(true,2), (false,5), (true,1), (false,7)])]
def secondaryData : Array Bands := #[([(false,6), (true,9), (false,7)],[(false,2), (true,5), (false,1), (true,7)]), ([(false,5), (true,11), (false,5)],[(false,3), (true,10), (false,1), (true,2)]), ([(false,5), (true,11), (false,6)],[(false,2), (true,10), (false,1), (true,3)]), ([(false,5), (true,10), (false,7)],[(false,1), (true,11), (false,1), (true,1), (false,1)]), ([(false,5), (true,10), (false,7)],[(false,1), (true,2), (false,1), (true,11)]), ([(false,5), (true,7), (false,1), (true,2), (false,7)],[(false,2), (true,13)]), ([(false,6), (true,9), (false,7)],[(false,2), (true,11), (false,1), (true,1)]), ([(false,6), (true,2), (false,1), (true,6), (false,7)],[(false,2), (true,13)]), ([(false,6), (true,9), (false,7)],[(false,3), (true,6), (false,1), (true,5)]), ([(false,7), (true,8), (false,7)],[(false,3), (true,10), (false,2)]), ([(false,7), (true,1), (false,1), (true,6), (false,7)],[(false,3), (true,12)]), ([(false,7), (true,4), (false,1), (true,3), (false,7)],[(false,4), (true,11)]), ([(false,8), (true,6), (false,8)],[(false,4), (true,11)]), ([(false,8), (true,7), (false,7)],[(false,5), (true,8), (false,2)]), ([(false,6), (true,9), (false,7)],[(false,3), (true,11), (false,1)]), ([(false,5), (true,5), (false,1), (true,5), (false,5)],[(false,3), (true,13)]), ([(false,5), (true,11), (false,6)],[(false,2), (true,5), (false,1), (true,7), (false,1)]), ([(false,5), (true,10), (false,7)],[(false,1), (true,5), (false,1), (true,8)]), ([(false,5), (true,10), (false,7)],[(false,2), (true,9), (false,1), (true,3)]), ([(false,5), (true,10), (false,7)],[(false,2), (true,1), (false,1), (true,11)]), ([(false,6), (true,5), (false,1), (true,3), (false,7)],[(false,2), (true,13)]), ([(false,6), (true,9), (false,7)],[(false,3), (true,9), (false,1), (true,1), (false,1)]), ([(false,6), (true,1), (false,1), (true,7), (false,7)],[(false,3), (true,12)]), ([(false,7), (true,8), (false,7)],[(false,3), (true,4), (false,1), (true,7)]), ([(false,7), (true,7), (false,8)],[(false,4), (true,11)]), ([(false,8), (true,7), (false,7)],[(false,4), (true,9), (false,1), (true,1)]), ([(false,8), (true,7), (false,7)],[(false,4), (true,1), (false,1), (true,9)]), ([(false,6), (true,2), (false,1), (true,6), (false,7)],[(false,2), (true,13)]), ([(false,5), (true,11), (false,5)],[(false,3), (true,7), (false,1), (true,5)]), ([(false,5), (true,11), (false,6)],[(false,2), (true,8), (false,1), (true,4), (false,1)]), ([(false,5), (true,7), (false,1), (true,2), (false,7)],[(false,1), (true,14)]), ([(false,5), (true,10), (false,7)],[(false,2), (true,12), (false,1)]), ([(false,5), (true,4), (false,1), (true,5), (false,7)],[(false,2), (true,13)]), ([(false,6), (true,8), (false,8)],[(false,2), (true,13)]), ([(false,6), (true,9), (false,7)],[(false,3), (true,12)]), ([(false,6), (true,9), (false,7)],[(false,3), (true,3), (false,1), (true,8)]), ([(false,7), (true,8), (false,7)],[(false,3), (true,7), (false,1), (true,4)]), ([(false,7), (true,8), (false,7)],[(false,4), (true,9), (false,1), (true,1)]), ([(false,7), (true,8), (false,7)],[(false,4), (true,1), (false,1), (true,9)]), ([(false,8), (true,3), (false,1), (true,3), (false,7)],[(false,4), (true,11)])]
def data (s : Bool) (g : Fin 40) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 40) : Prop :=
  let i := source s g
  let k := size 1483 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 40) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 40, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 40, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 40) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 40) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 40,
    actualRunCap (size 1483 (source false g)) (size 1483 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 40,
    slots g*cap g-(1483-size 1483 g-size 1483 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 40) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_40_59_164_band : GridSpan 40 59 164 (expected 40 59 164) := by
  have hr : expected 40 59 164 = 1483 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1483 (source false g)) (size 1483 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1483-size 1483 g-size 1483 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_40_59_164_band
end
end RectangularH3.Centered.FloorRoster.NewBand40_59_164
