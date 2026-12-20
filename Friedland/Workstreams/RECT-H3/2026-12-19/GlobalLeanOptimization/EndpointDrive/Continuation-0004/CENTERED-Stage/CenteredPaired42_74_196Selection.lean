import CenteredPairedBandHelpers
namespace RectangularH3.Centered.FloorRoster.NewBand42_74_196
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 42) : Nat := (#[19, 20, 20, 20, 19, 19, 20, 20, 20, 19, 19, 20, 20, 20, 19, 19, 20, 20, 20, 20, 19, 19, 20, 20, 20, 19, 19, 20, 20, 20, 19, 19, 20, 20, 20, 19, 19, 20, 20, 20, 20, 19] : Array Nat)[i.val]!
def literalMask (i : Fin 42) : Nat := (#[17587891601280, 70366597742336, 140186659848064, 140735341919488, 138534170656512, 70091719311104, 140735341854464, 140736415661440, 140733194174208, 140733193910016, 35177930161920, 140726751985408, 140735341395840, 140698834697984, 131937100889600, 34080566017792, 136335147925248, 140666622443392, 105552043573120, 140185586106112, 140731046428416, 17587891601280, 70366597742336, 140186659848064, 140735341919488, 138534170656512, 70091719311104, 140735341854464, 140736415661440, 140733194174208, 140733193910016, 35177930161920, 140726751985408, 140735341395840, 140698834697984, 131937100889600, 34080566017792, 136335147925248, 140666622443392, 105552043573120, 140185586106112, 140731046428416] : Array Nat)[i.val]!
def literalDiff (i : Fin 42) : Nat := size 1966 i + size 1966 (succ i) - 74

def actualPlan : Plan 42 74 1966 where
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

private theorem ha : 4 ≤ 42 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 42) : Fin 42 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 42) : Fin 42 := reverse g ⟨0,by decide⟩
def slots (g : Fin 42) : Nat := 196-(size 1966 g+size 1966 (pred g))
def cap (g : Fin 42) : Nat := 74-size 1966 g

private theorem hc : ∀ g : Fin 42, size 1966 g + size 1966 (pred g)≤196 := by decide +kernel
private abbrev Bs (g : Fin 42) := actualPlan.cyclicBanks (c:=196) ha hn hc g
private theorem hp : ∀ g, size 1966 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1966 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,8), (false,19)],[(true,4), (false,8), (true,1), (false,7)]), ([(true,8), (false,20)],[(true,3), (false,1), (true,1), (false,14)]), ([(true,7), (false,20)],[(true,5), (false,12), (true,2)]), ([(true,8), (false,19)],[(true,4), (false,15), (true,1)]), ([(true,7), (false,20)],[(true,3), (false,9), (true,1), (false,7)]), ([(true,8), (false,1), (true,1), (false,17)],[(true,4), (false,16)]), ([(true,8), (false,20)],[(true,4), (false,9), (true,1), (false,5)]), ([(true,8), (false,19)],[(true,4), (false,7), (true,1), (false,7)]), ([(true,8), (false,8), (true,1), (false,10)],[(true,4), (false,16)]), ([(true,7), (false,2), (true,1), (false,17)],[(true,3), (false,17)]), ([(true,8), (false,10), (true,1), (false,8)],[(true,5), (false,15)]), ([(true,8), (false,3), (true,1), (false,16)],[(true,4), (false,15)]), ([(true,8), (false,19)],[(true,4), (false,1), (true,1), (false,12), (true,1)]), ([(true,8), (false,19)],[(true,4), (false,2), (true,1), (false,13)]), ([(true,7), (false,12), (true,1), (false,7)],[(true,4), (false,16)]), ([(true,8), (false,19)],[(true,5), (false,3), (true,1), (false,11)]), ([(true,9), (false,19)],[(true,4), (false,11), (true,1), (false,3)]), ([(true,8), (false,19)],[(true,5), (false,8), (true,1), (false,4), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,10), (true,1), (false,4)]), ([(true,7), (false,20)],[(true,4), (false,5), (true,1), (false,10)]), ([(true,7), (false,20)],[(true,3), (false,15), (true,1), (false,1)]), ([(true,8), (false,19)],[(true,4), (false,8), (true,1), (false,7)]), ([(true,8), (false,20)],[(true,3), (false,1), (true,1), (false,14)]), ([(true,7), (false,20)],[(true,5), (false,12), (true,2)]), ([(true,8), (false,19)],[(true,4), (false,15), (true,1)]), ([(true,7), (false,20)],[(true,3), (false,9), (true,1), (false,7)]), ([(true,8), (false,1), (true,1), (false,17)],[(true,4), (false,16)]), ([(true,8), (false,20)],[(true,4), (false,9), (true,1), (false,5)]), ([(true,8), (false,19)],[(true,4), (false,7), (true,1), (false,7)]), ([(true,8), (false,8), (true,1), (false,10)],[(true,4), (false,16)]), ([(true,7), (false,2), (true,1), (false,17)],[(true,3), (false,17)]), ([(true,8), (false,10), (true,1), (false,8)],[(true,5), (false,15)]), ([(true,8), (false,3), (true,1), (false,16)],[(true,4), (false,15)]), ([(true,8), (false,19)],[(true,4), (false,1), (true,1), (false,12), (true,1)]), ([(true,8), (false,19)],[(true,4), (false,2), (true,1), (false,13)]), ([(true,7), (false,12), (true,1), (false,7)],[(true,4), (false,16)]), ([(true,8), (false,19)],[(true,5), (false,3), (true,1), (false,11)]), ([(true,9), (false,19)],[(true,4), (false,11), (true,1), (false,3)]), ([(true,8), (false,19)],[(true,5), (false,8), (true,1), (false,4), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,10), (true,1), (false,4)]), ([(true,7), (false,20)],[(true,4), (false,5), (true,1), (false,10)]), ([(true,7), (false,20)],[(true,3), (false,15), (true,1), (false,1)])]
def secondaryData : Array Bands := #[([(false,7), (true,13), (false,7)],[(false,3), (true,15), (false,1), (true,1)]), ([(false,8), (true,12), (false,7)],[(false,4), (true,8), (false,1), (true,7)]), ([(false,8), (true,11), (false,9)],[(false,3), (true,1), (false,1), (true,14)]), ([(false,7), (true,12), (false,8)],[(false,5), (true,12), (false,2)]), ([(false,8), (true,12), (false,7)],[(false,4), (true,15), (false,1)]), ([(false,7), (true,13), (false,7)],[(false,3), (true,9), (false,1), (true,7)]), ([(false,8), (true,1), (false,1), (true,10), (false,7)],[(false,4), (true,16)]), ([(false,8), (true,11), (false,9)],[(false,4), (true,9), (false,1), (true,5)]), ([(false,8), (true,11), (false,8)],[(false,4), (true,7), (false,1), (true,7)]), ([(false,8), (true,8), (false,1), (true,3), (false,7)],[(false,4), (true,16)]), ([(false,7), (true,2), (false,1), (true,10), (false,7)],[(false,3), (true,17)]), ([(false,8), (true,10), (false,1), (true,1), (false,7)],[(false,5), (true,15)]), ([(false,8), (true,3), (false,1), (true,7), (false,9)],[(false,4), (true,15)]), ([(false,8), (true,11), (false,8)],[(false,4), (true,1), (false,1), (true,12), (false,1)]), ([(false,8), (true,12), (false,7)],[(false,4), (true,2), (false,1), (true,13)]), ([(false,7), (true,12), (false,8)],[(false,4), (true,16)]), ([(false,8), (true,12), (false,7)],[(false,5), (true,3), (false,1), (true,11)]), ([(false,9), (true,10), (false,9)],[(false,4), (true,11), (false,1), (true,3)]), ([(false,8), (true,11), (false,8)],[(false,5), (true,8), (false,1), (true,4), (false,1)]), ([(false,8), (true,12), (false,7)],[(false,5), (true,10), (false,1), (true,4)]), ([(false,7), (true,13), (false,7)],[(false,4), (true,5), (false,1), (true,10)]), ([(false,7), (true,13), (false,7)],[(false,3), (true,15), (false,1), (true,1)]), ([(false,8), (true,12), (false,7)],[(false,4), (true,8), (false,1), (true,7)]), ([(false,8), (true,11), (false,9)],[(false,3), (true,1), (false,1), (true,14)]), ([(false,7), (true,12), (false,8)],[(false,5), (true,12), (false,2)]), ([(false,8), (true,12), (false,7)],[(false,4), (true,15), (false,1)]), ([(false,7), (true,13), (false,7)],[(false,3), (true,9), (false,1), (true,7)]), ([(false,8), (true,1), (false,1), (true,10), (false,7)],[(false,4), (true,16)]), ([(false,8), (true,11), (false,9)],[(false,4), (true,9), (false,1), (true,5)]), ([(false,8), (true,11), (false,8)],[(false,4), (true,7), (false,1), (true,7)]), ([(false,8), (true,8), (false,1), (true,3), (false,7)],[(false,4), (true,16)]), ([(false,7), (true,2), (false,1), (true,10), (false,7)],[(false,3), (true,17)]), ([(false,8), (true,10), (false,1), (true,1), (false,7)],[(false,5), (true,15)]), ([(false,8), (true,3), (false,1), (true,7), (false,9)],[(false,4), (true,15)]), ([(false,8), (true,11), (false,8)],[(false,4), (true,1), (false,1), (true,12), (false,1)]), ([(false,8), (true,12), (false,7)],[(false,4), (true,2), (false,1), (true,13)]), ([(false,7), (true,12), (false,8)],[(false,4), (true,16)]), ([(false,8), (true,12), (false,7)],[(false,5), (true,3), (false,1), (true,11)]), ([(false,9), (true,10), (false,9)],[(false,4), (true,11), (false,1), (true,3)]), ([(false,8), (true,11), (false,8)],[(false,5), (true,8), (false,1), (true,4), (false,1)]), ([(false,8), (true,12), (false,7)],[(false,5), (true,10), (false,1), (true,4)]), ([(false,7), (true,13), (false,7)],[(false,4), (true,5), (false,1), (true,10)])]
def data (s : Bool) (g : Fin 42) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 42) : Prop :=
  let i := source s g
  let k := size 1966 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 42) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 42, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 42, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 42) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 42) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 42,
    actualRunCap (size 1966 (source false g)) (size 1966 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 42,
    slots g*cap g-(1966-size 1966 g-size 1966 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 42) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_42_74_196_band : GridSpan 42 74 196 (expected 42 74 196) := by
  have hr : expected 42 74 196 = 1966 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1966 (source false g)) (size 1966 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1966-size 1966 g-size 1966 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_42_74_196_band
end
end RectangularH3.Centered.FloorRoster.NewBand42_74_196
