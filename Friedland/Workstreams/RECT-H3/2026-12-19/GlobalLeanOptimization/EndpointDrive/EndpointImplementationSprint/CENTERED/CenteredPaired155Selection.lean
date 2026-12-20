import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand41_42_155
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 41) : Nat := (#[13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 13, 13, 13, 13, 12, 13, 13, 13, 13, 12, 13] : Array Nat)[i.val]!
def literalMask (i : Fin 41) : Nat := (#[125575152, 132915192, 116924384, 259530736, 134094840, 133709792, 66723832, 133963232, 131866608, 134159352, 200818656, 259923960, 133963632, 268181488, 133701344, 131604464, 134092792, 234373088, 251404280, 132915168, 267919344, 132063224, 263733232, 266215416, 133963728, 234627056, 133177312, 267919328, 129900536, 99631072, 263987192, 133701600, 234364912, 134160344, 265830368, 133570552, 100409312, 259792880, 134156280, 133185520, 66985976] : Array Nat)[i.val]!
def literalDiff (i : Fin 41) : Nat := size 1131 i + size 1131 (succ i) - 42

def actualPlan : Plan 41 42 1131 where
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
def slots (g : Fin 41) : Nat := 155-(size 1131 g+size 1131 (pred g))
def cap (g : Fin 41) : Nat := 42-size 1131 g

private theorem hc : ∀ g : Fin 41, size 1131 g + size 1131 (pred g)≤155 := by decide +kernel
private abbrev Bs (g : Fin 41) := actualPlan.cyclicBanks (c:=155) ha hn hc g
private theorem hp : ∀ g, size 1131 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1131 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,4), (false,12)],[(true,4), (false,7), (true,1)]), ([(true,3), (false,12)],[(true,2), (false,9), (true,2)]), ([(true,4), (false,10)],[(true,4), (false,5), (true,1), (false,3)]), ([(true,3), (false,12)],[(true,3), (false,2), (true,1), (false,6), (true,1)]), ([(true,5), (false,9)],[(true,5), (false,5), (true,1), (false,2)]), ([(true,4), (false,11)],[(true,4), (false,4), (true,1), (false,4)]), ([(true,3), (false,11)],[(true,3), (false,10)]), ([(true,5), (false,10)],[(true,4), (false,8), (true,1)]), ([(true,3), (false,12)],[(true,2), (false,1), (true,1), (false,7), (true,2)]), ([(true,5), (false,4), (true,1), (false,4)],[(true,4), (false,9)]), ([(true,4), (false,11)],[(true,3), (false,3), (true,1), (false,5), (true,1)]), ([(true,3), (false,7), (true,1), (false,3)],[(true,2), (false,11)]), ([(true,5), (false,11)],[(true,3), (false,7), (true,1), (false,1)]), ([(true,3), (false,12)],[(true,2), (false,6), (true,1), (false,4)]), ([(true,4), (false,3), (true,1), (false,6)],[(true,4), (false,9)]), ([(true,4), (false,11)],[(true,3), (false,10)]), ([(true,5), (false,3), (true,1), (false,5)],[(true,5), (false,8)]), ([(true,4), (false,11)],[(true,4), (false,2), (true,1), (false,5), (true,1)]), ([(true,3), (false,8), (true,1), (false,2)],[(true,3), (false,10)]), ([(true,5), (false,10)],[(true,4), (false,6), (true,1), (false,2)]), ([(true,3), (false,12)],[(true,3), (false,6), (true,1), (false,3)]), ([(true,5), (false,9)],[(true,4), (false,2), (true,1), (false,6)]), ([(true,4), (false,11)],[(true,4), (false,9)]), ([(true,3), (false,11)],[(true,2), (false,5), (true,1), (false,5)]), ([(true,4), (false,11)],[(true,4), (false,3), (true,1), (false,5)]), ([(true,3), (false,12)],[(true,2), (false,4), (true,1), (false,6)]), ([(true,4), (false,1), (true,1), (false,8)],[(true,4), (false,9)]), ([(true,4), (false,11)],[(true,3), (false,7), (true,1), (false,2)]), ([(true,5), (false,9)],[(true,6), (false,7)]), ([(true,5), (false,10)],[(true,4), (false,9)]), ([(true,3), (false,11)],[(true,3), (false,5), (true,1), (false,4)]), ([(true,5), (false,11)],[(true,4), (false,5), (true,1), (false,1), (true,1)]), ([(true,3), (false,12)],[(true,3), (false,4), (true,1), (false,5)]), ([(true,5), (false,9)],[(true,5), (false,8)]), ([(true,4), (false,11)],[(true,4), (false,6), (true,1), (false,2)]), ([(true,3), (false,2), (true,1), (false,8)],[(true,2), (false,11)]), ([(true,5), (false,11)],[(true,3), (false,2), (true,1), (false,6)]), ([(true,3), (false,12)],[(true,2), (false,2), (true,1), (false,7), (true,1)]), ([(true,5), (false,9)],[(true,4), (false,7), (true,1), (false,1)]), ([(true,4), (false,11)],[(true,3), (false,5), (true,1), (false,4)]), ([(true,3), (false,9), (true,1), (false,1)],[(true,2), (false,11)])]
def secondaryData : Array Bands := #[([(false,3), (true,9), (false,2)],[(false,2), (true,11)]), ([(false,4), (true,10), (false,2)],[(false,4), (true,7), (false,1)]), ([(false,3), (true,10), (false,2)],[(false,2), (true,9), (false,2)]), ([(false,4), (true,9), (false,1)],[(false,4), (true,5), (false,1), (true,3)]), ([(false,3), (true,10), (false,2)],[(false,3), (true,2), (false,1), (true,6), (false,1)]), ([(false,5), (true,8), (false,1)],[(false,5), (true,5), (false,1), (true,2)]), ([(false,4), (true,9), (false,2)],[(false,4), (true,4), (false,1), (true,4)]), ([(false,3), (true,10), (false,1)],[(false,3), (true,10)]), ([(false,5), (true,9), (false,1)],[(false,4), (true,8), (false,1)]), ([(false,3), (true,10), (false,2)],[(false,2), (true,1), (false,1), (true,7), (false,2)]), ([(false,5), (true,4), (false,1), (true,3), (false,1)],[(false,4), (true,9)]), ([(false,4), (true,9), (false,2)],[(false,3), (true,3), (false,1), (true,5), (false,1)]), ([(false,3), (true,7), (false,1), (true,2), (false,1)],[(false,2), (true,11)]), ([(false,5), (true,9), (false,2)],[(false,3), (true,7), (false,1), (true,1)]), ([(false,3), (true,10), (false,2)],[(false,2), (true,6), (false,1), (true,4)]), ([(false,4), (true,3), (false,1), (true,5), (false,1)],[(false,4), (true,9)]), ([(false,4), (true,9), (false,2)],[(false,3), (true,10)]), ([(false,5), (true,3), (false,1), (true,4), (false,1)],[(false,5), (true,8)]), ([(false,4), (true,9), (false,2)],[(false,4), (true,2), (false,1), (true,5), (false,1)]), ([(false,3), (true,8), (false,1), (true,1), (false,1)],[(false,3), (true,10)]), ([(false,5), (true,9), (false,1)],[(false,4), (true,6), (false,1), (true,2)]), ([(false,3), (true,10), (false,2)],[(false,3), (true,6), (false,1), (true,3)]), ([(false,5), (true,8), (false,1)],[(false,4), (true,2), (false,1), (true,6)]), ([(false,4), (true,9), (false,2)],[(false,4), (true,9)]), ([(false,3), (true,10), (false,1)],[(false,2), (true,5), (false,1), (true,5)]), ([(false,4), (true,10), (false,1)],[(false,4), (true,3), (false,1), (true,5)]), ([(false,3), (true,10), (false,2)],[(false,2), (true,4), (false,1), (true,6)]), ([(false,4), (true,1), (false,1), (true,7), (false,1)],[(false,4), (true,9)]), ([(false,4), (true,9), (false,2)],[(false,3), (true,7), (false,1), (true,2)]), ([(false,5), (true,8), (false,1)],[(false,6), (true,7)]), ([(false,5), (true,8), (false,2)],[(false,4), (true,9)]), ([(false,3), (true,10), (false,1)],[(false,3), (true,5), (false,1), (true,4)]), ([(false,5), (true,9), (false,2)],[(false,4), (true,5), (false,1), (true,1), (false,1)]), ([(false,3), (true,10), (false,2)],[(false,3), (true,4), (false,1), (true,5)]), ([(false,5), (true,8), (false,1)],[(false,5), (true,8)]), ([(false,4), (true,9), (false,2)],[(false,4), (true,6), (false,1), (true,2)]), ([(false,3), (true,2), (false,1), (true,7), (false,1)],[(false,2), (true,11)]), ([(false,5), (true,9), (false,2)],[(false,3), (true,2), (false,1), (true,6)]), ([(false,3), (true,10), (false,2)],[(false,2), (true,2), (false,1), (true,7), (false,1)]), ([(false,5), (true,8), (false,1)],[(false,4), (true,7), (false,1), (true,1)]), ([(false,4), (true,9), (false,2)],[(false,3), (true,5), (false,1), (true,4)])]
def data (s : Bool) (g : Fin 41) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 41) : Prop :=
  let i := source s g
  let k := size 1131 i-literalTail i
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
    actualRunCap (size 1131 (source false g)) (size 1131 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 41,
    slots g*cap g-(1131-size 1131 g-size 1131 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 41) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_41_42_155_band : GridSpan 41 42 155 (expected 41 42 155) := by
  have hr : expected 41 42 155 = 1131 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1131 (source false g)) (size 1131 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1131-size 1131 g-size 1131 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_41_42_155_band
end
end RectangularH3.Centered.FloorRoster.NewBand41_42_155
