import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand30_32_99
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 30) : Nat := (#[7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7] : Array Nat)[i.val]!
def literalMask (i : Fin 30) : Nat := (#[376896, 983264, 491744, 753904, 901360, 475384, 508152, 385272, 499964, 778492, 487676, 520444, 487678, 491768, 884848, 376896, 983264, 491744, 753904, 901360, 475384, 508152, 385272, 499964, 778492, 487676, 520444, 487678, 491768, 884848] : Array Nat)[i.val]!
def literalDiff (i : Fin 30) : Nat := size 598 i + size 598 (succ i) - 32

def actualPlan : Plan 30 32 598 where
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

private theorem ha : 4 ≤ 30 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 30) : Fin 30 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 30) : Fin 30 := reverse g ⟨0,by decide⟩
def slots (g : Fin 30) : Nat := 99-(size 598 g+size 598 (pred g))
def cap (g : Fin 30) : Nat := 32-size 598 g

private theorem hc : ∀ g : Fin 30, size 598 g + size 598 (pred g)≤99 := by decide +kernel
private abbrev Bs (g : Fin 30) := actualPlan.cyclicBanks (c:=99) ha hn hc g
private theorem hp : ∀ g, size 598 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 598 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,3), (false,9)],[(true,3), (false,4), (true,1)]), ([(true,4), (false,9)],[(true,2), (false,2), (true,1), (false,2)]), ([(true,6), (false,6)],[(true,2), (false,3), (true,1), (false,1)]), ([(true,5), (false,7)],[(true,4), (false,4)]), ([(true,5), (false,7)],[(true,3), (false,4), (true,1)]), ([(true,4), (false,8)],[(true,3), (false,3), (true,1), (false,1)]), ([(true,4), (false,8)],[(true,2), (false,3), (true,1), (false,2)]), ([(true,3), (false,9)],[(true,2), (false,1), (true,1), (false,3), (true,1)]), ([(true,3), (false,9)],[(true,2), (false,5), (true,1)]), ([(true,3), (false,9)],[(true,1), (false,4), (true,1), (false,1), (true,1)]), ([(true,2), (false,10)],[(true,1), (false,1), (true,1), (false,4), (true,1)]), ([(true,2), (false,10)],[(true,1), (false,5), (true,1), (false,1)]), ([(true,2), (false,10)],[(false,3), (true,1), (false,3), (true,1)]), ([(true,2), (false,10)],[(false,7), (true,1)]), ([(true,1), (false,11)],[(false,3), (true,1), (false,3), (true,1)]), ([(true,3), (false,9)],[(true,3), (false,4), (true,1)]), ([(true,4), (false,9)],[(true,2), (false,2), (true,1), (false,2)]), ([(true,6), (false,6)],[(true,2), (false,3), (true,1), (false,1)]), ([(true,5), (false,7)],[(true,4), (false,4)]), ([(true,5), (false,7)],[(true,3), (false,4), (true,1)]), ([(true,4), (false,8)],[(true,3), (false,3), (true,1), (false,1)]), ([(true,4), (false,8)],[(true,2), (false,3), (true,1), (false,2)]), ([(true,3), (false,9)],[(true,2), (false,1), (true,1), (false,3), (true,1)]), ([(true,3), (false,9)],[(true,2), (false,5), (true,1)]), ([(true,3), (false,9)],[(true,1), (false,4), (true,1), (false,1), (true,1)]), ([(true,2), (false,10)],[(true,1), (false,1), (true,1), (false,4), (true,1)]), ([(true,2), (false,10)],[(true,1), (false,5), (true,1), (false,1)]), ([(true,2), (false,10)],[(false,3), (true,1), (false,3), (true,1)]), ([(true,2), (false,10)],[(false,7), (true,1)]), ([(true,1), (false,11)],[(false,3), (true,1), (false,3), (true,1)])]
def secondaryData : Array Bands := #[([(false,1), (true,7), (false,4)],[(true,3), (false,1), (true,3), (false,1)]), ([(false,3), (true,5), (false,4)],[(false,3), (true,4), (false,1)]), ([(false,4), (true,3), (false,6)],[(false,2), (true,2), (false,1), (true,2)]), ([(false,6), (true,1), (false,5)],[(false,2), (true,3), (false,1), (true,1)]), ([(false,5), (true,3), (false,4)],[(false,4), (true,4)]), ([(false,5), (true,3), (false,4)],[(false,3), (true,4), (false,1)]), ([(false,4), (true,4), (false,4)],[(false,3), (true,3), (false,1), (true,1)]), ([(false,4), (true,4), (false,4)],[(false,2), (true,3), (false,1), (true,2)]), ([(false,3), (true,5), (false,4)],[(false,2), (true,1), (false,1), (true,3), (false,1)]), ([(false,3), (true,5), (false,4)],[(false,2), (true,5), (false,1)]), ([(false,3), (true,5), (false,4)],[(false,1), (true,4), (false,1), (true,1), (false,1)]), ([(false,2), (true,6), (false,4)],[(false,1), (true,1), (false,1), (true,4), (false,1)]), ([(false,2), (true,6), (false,4)],[(false,1), (true,5), (false,1), (true,1)]), ([(false,2), (true,6), (false,4)],[(true,3), (false,1), (true,3), (false,1)]), ([(false,2), (true,6), (false,4)],[(true,7), (false,1)]), ([(false,1), (true,7), (false,4)],[(true,3), (false,1), (true,3), (false,1)]), ([(false,3), (true,5), (false,4)],[(false,3), (true,4), (false,1)]), ([(false,4), (true,3), (false,6)],[(false,2), (true,2), (false,1), (true,2)]), ([(false,6), (true,1), (false,5)],[(false,2), (true,3), (false,1), (true,1)]), ([(false,5), (true,3), (false,4)],[(false,4), (true,4)]), ([(false,5), (true,3), (false,4)],[(false,3), (true,4), (false,1)]), ([(false,4), (true,4), (false,4)],[(false,3), (true,3), (false,1), (true,1)]), ([(false,4), (true,4), (false,4)],[(false,2), (true,3), (false,1), (true,2)]), ([(false,3), (true,5), (false,4)],[(false,2), (true,1), (false,1), (true,3), (false,1)]), ([(false,3), (true,5), (false,4)],[(false,2), (true,5), (false,1)]), ([(false,3), (true,5), (false,4)],[(false,1), (true,4), (false,1), (true,1), (false,1)]), ([(false,2), (true,6), (false,4)],[(false,1), (true,1), (false,1), (true,4), (false,1)]), ([(false,2), (true,6), (false,4)],[(false,1), (true,5), (false,1), (true,1)]), ([(false,2), (true,6), (false,4)],[(true,3), (false,1), (true,3), (false,1)]), ([(false,2), (true,6), (false,4)],[(true,7), (false,1)])]
def data (s : Bool) (g : Fin 30) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 30) : Prop :=
  let i := source s g
  let k := size 598 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 30) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 30, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 30, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 30) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 30) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 30,
    actualRunCap (size 598 (source false g)) (size 598 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 30,
    slots g*cap g-(598-size 598 g-size 598 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 30) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_30_32_99_band : GridSpan 30 32 99 (expected 30 32 99) := by
  have hr : expected 30 32 99 = 598 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 598 (source false g)) (size 598 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(598-size 598 g-size 598 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_30_32_99_band
end
end RectangularH3.Centered.FloorRoster.NewBand30_32_99
