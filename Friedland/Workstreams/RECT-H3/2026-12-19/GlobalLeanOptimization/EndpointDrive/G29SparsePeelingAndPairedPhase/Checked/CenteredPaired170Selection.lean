import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand170
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 25) : Nat := (#[20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21] : Array Nat)[i.val]!
def literalMask (i : Fin 25) : Nat := (#[280373318647744, 281438470537152, 140733194436544, 272676737253248, 281197952368512, 281464240340864, 246286310702976, 280371171164032, 281436323053440, 70360155291520, 277072636280576, 281333243838208, 281466387824384, 131932806446848, 281191509917440, 281457797889792, 123136713424384, 140179143654912, 281449207954944, 123128123489792, 140170553720320, 140703129665024, 281462092857088, 211101939662720, 562947808032640] : Array Nat)[i.val]!
def literalDiff (i : Fin 25) : Nat := size 1201 i + size 1201 (succ i) - 76

def actualPlan : Plan 25 76 1201 where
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
def slots (g : Fin 25) : Nat := 170-(size 1201 g+size 1201 (pred g))
def cap (g : Fin 25) : Nat := 76-size 1201 g

private theorem hc : ∀ g : Fin 25, size 1201 g + size 1201 (pred g)≤170 := by decide +kernel
private abbrev Bs (g : Fin 25) := actualPlan.cyclicBanks (c:=170) ha hn hc g
private theorem hp : ∀ g, size 1201 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1201 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,7), (false,20)],[(true,5), (false,14), (true,1), (false,1)]), ([(true,7), (false,4), (true,1), (false,16)],[(true,3), (false,18)]), ([(true,6), (false,22)],[(true,3), (false,9), (true,1), (false,7)]), ([(true,6), (false,22)],[(true,3), (false,4), (true,1), (false,12)]), ([(true,6), (false,22)],[(true,4), (false,15), (true,1)]), ([(true,7), (false,21)],[(true,3), (false,12), (true,1), (false,4)]), ([(true,7), (false,21)],[(true,3), (false,7), (true,1), (false,9)]), ([(true,7), (false,21)],[(true,3), (false,2), (true,1), (false,14)]), ([(true,7), (false,21)],[(true,4), (false,13), (true,1), (false,2)]), ([(true,7), (false,21)],[(true,4), (false,8), (true,1), (false,7)]), ([(true,7), (false,21)],[(true,4), (false,3), (true,1), (false,12)]), ([(true,7), (false,21)],[(true,5), (false,13), (true,2)]), ([(true,8), (false,20)],[(true,4), (false,10), (true,1), (false,5)]), ([(true,8), (false,20)],[(true,4), (false,5), (true,1), (false,10)]), ([(true,8), (false,20)],[(true,5), (false,15)]), ([(true,8), (false,20)],[(true,5), (false,10), (true,1), (false,3), (true,1)]), ([(true,8), (false,20)],[(true,5), (false,5), (true,1), (false,9)]), ([(true,8), (false,20)],[(true,6), (false,14)]), ([(true,9), (false,19)],[(true,5), (false,11), (true,1), (false,2), (true,1)]), ([(true,9), (false,19)],[(true,5), (false,6), (true,1), (false,7), (true,1)]), ([(true,9), (false,19)],[(true,5), (false,1), (true,1), (false,13)]), ([(true,9), (false,19)],[(true,6), (false,10), (true,1), (false,2), (true,1)]), ([(true,9), (false,19)],[(true,6), (false,5), (true,1), (false,7), (true,1)]), ([(true,9), (false,19)],[(true,7), (false,12), (true,1)]), ([(true,8), (false,20)],[(true,4), (false,1), (true,1), (false,14)])]
def secondaryData : Array Bands := #[([(false,8), (true,12), (false,8)],[(false,4), (true,1), (false,1), (true,14)]), ([(false,7), (true,14), (false,6)],[(false,5), (true,14), (false,1), (true,1)]), ([(false,7), (true,4), (false,1), (true,9), (false,7)],[(false,3), (true,18)]), ([(false,6), (true,14), (false,8)],[(false,3), (true,9), (false,1), (true,7)]), ([(false,6), (true,14), (false,8)],[(false,3), (true,4), (false,1), (true,12)]), ([(false,6), (true,14), (false,8)],[(false,4), (true,15), (false,1)]), ([(false,7), (true,13), (false,8)],[(false,3), (true,12), (false,1), (true,4)]), ([(false,7), (true,13), (false,8)],[(false,3), (true,7), (false,1), (true,9)]), ([(false,7), (true,13), (false,8)],[(false,3), (true,2), (false,1), (true,14)]), ([(false,7), (true,13), (false,8)],[(false,4), (true,13), (false,1), (true,2)]), ([(false,7), (true,13), (false,8)],[(false,4), (true,8), (false,1), (true,7)]), ([(false,7), (true,13), (false,8)],[(false,4), (true,3), (false,1), (true,12)]), ([(false,7), (true,13), (false,8)],[(false,5), (true,13), (false,2)]), ([(false,8), (true,12), (false,8)],[(false,4), (true,10), (false,1), (true,5)]), ([(false,8), (true,12), (false,8)],[(false,4), (true,5), (false,1), (true,10)]), ([(false,8), (true,12), (false,8)],[(false,5), (true,15)]), ([(false,8), (true,12), (false,8)],[(false,5), (true,10), (false,1), (true,3), (false,1)]), ([(false,8), (true,12), (false,8)],[(false,5), (true,5), (false,1), (true,9)]), ([(false,8), (true,12), (false,8)],[(false,6), (true,14)]), ([(false,9), (true,11), (false,8)],[(false,5), (true,11), (false,1), (true,2), (false,1)]), ([(false,9), (true,11), (false,8)],[(false,5), (true,6), (false,1), (true,7), (false,1)]), ([(false,9), (true,11), (false,8)],[(false,5), (true,1), (false,1), (true,13)]), ([(false,9), (true,11), (false,8)],[(false,6), (true,10), (false,1), (true,2), (false,1)]), ([(false,9), (true,11), (false,8)],[(false,6), (true,5), (false,1), (true,7), (false,1)]), ([(false,9), (true,11), (false,8)],[(false,7), (true,12), (false,1)])]
def data (s : Bool) (g : Fin 25) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 25) : Prop :=
  let i := source s g
  let k := size 1201 i-literalTail i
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
    actualRunCap (size 1201 (source false g)) (size 1201 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 25,
    slots g*cap g-(1201-size 1201 g-size 1201 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 25) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_25_76_170_band : GridSpan 25 76 170 (expected 25 76 170) := by
  have hr : expected 25 76 170 = 1201 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1201 (source false g)) (size 1201 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1201-size 1201 g-size 1201 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_25_76_170_band
end
end RectangularH3.Centered.FloorRoster.NewBand170
