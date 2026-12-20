import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand26_103_202
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 26) : Nat := (#[23, 23, 24, 24, 23, 23, 24, 24, 23, 23, 24, 24, 23, 24, 24, 23, 23, 24, 24, 23, 23, 24, 24, 23, 24, 24] : Array Nat)[i.val]!
def literalMask (i : Fin 26) : Nat := (#[9223363240770009088, 9223350046630606848, 9223367638825007104, 9223345648592484352, 4467562034266894336, 9214356041515399168, 9187334443759564800, 9214347245430765568, 9223328056398049280, 6917511435463424000, 9223363240778524672, 16140883472326586368, 9222241738909808640, 9218864039197669376, 9222237340871686144, 9223363240770138112, 8646902488466716672, 6917520231564834816, 18158496105388570624, 9221111440956452864, 9223222503281784832, 9223363240778266624, 9223213707197151232, 4539624026351335424, 8935137262673328128, 18410706480614340608] : Array Nat)[i.val]!
def literalDiff (i : Fin 26) : Nat := size 1645 i + size 1645 (succ i) - 103

def actualPlan : Plan 26 103 1645 where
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
def slots (g : Fin 26) : Nat := 202-(size 1645 g+size 1645 (pred g))
def cap (g : Fin 26) : Nat := 103-size 1645 g

private theorem hc : ∀ g : Fin 26, size 1645 g + size 1645 (pred g)≤202 := by decide +kernel
private abbrev Bs (g : Fin 26) := actualPlan.cyclicBanks (c:=202) ha hn hc g
private theorem hp : ∀ g, size 1645 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1645 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,11), (false,28)],[(true,3), (false,16), (true,1), (false,4)]), ([(true,11), (false,29)],[(true,3), (false,12), (true,1), (false,8)]), ([(true,11), (false,6), (true,1), (false,22)],[(true,3), (false,20)]), ([(true,11), (false,29)],[(true,2), (false,2), (true,1), (false,18)]), ([(true,11), (false,4), (true,1), (false,23)],[(true,3), (false,21)]), ([(true,11), (false,29)],[(true,3), (false,1), (true,1), (false,18), (true,1)]), ([(true,12), (false,28)],[(true,3), (false,14), (true,1), (false,4), (true,1)]), ([(true,11), (false,29)],[(true,3), (false,10), (true,1), (false,9)]), ([(true,11), (false,28)],[(true,4), (false,12), (true,1), (false,7)]), ([(true,11), (false,29)],[(true,4), (false,9), (true,1), (false,9), (true,1)]), ([(true,12), (false,28)],[(true,3), (false,2), (true,1), (false,17)]), ([(true,11), (false,29)],[(true,4), (false,17), (true,1), (false,1)]), ([(true,11), (false,1), (true,1), (false,26)],[(true,4), (false,20)]), ([(true,12), (false,28)],[(true,4), (false,17), (true,1), (false,2)]), ([(true,11), (false,29)],[(true,2), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,3), (false,10), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,7), (true,1), (false,12), (true,1)]), ([(true,12), (false,28)],[(true,3), (false,20)]), ([(true,11), (false,29)],[(true,3), (false,16), (true,1), (false,3)]), ([(true,11), (false,28)],[(true,4), (false,18), (true,1), (false,1)]), ([(true,11), (false,29)],[(true,4), (false,14), (true,1), (false,5)]), ([(true,12), (false,28)],[(true,3), (false,8), (true,1), (false,11)]), ([(true,11), (false,29)],[(true,3), (false,4), (true,1), (false,15)]), ([(true,11), (false,7), (true,1), (false,20)],[(true,4), (false,20)]), ([(true,11), (false,29)],[(true,4), (false,3), (true,1), (false,15), (true,1)]), ([(true,11), (false,29)],[(true,2), (false,14), (true,1), (false,5), (true,1)])]
def secondaryData : Array Bands := #[([(false,11), (true,12), (false,17)],[(false,2), (true,14), (false,1), (true,5), (false,1)]), ([(false,11), (true,13), (false,15)],[(false,3), (true,16), (false,1), (true,4)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,12), (false,1), (true,8)]), ([(false,11), (true,6), (false,1), (true,5), (false,17)],[(false,3), (true,20)]), ([(false,11), (true,12), (false,17)],[(false,2), (true,2), (false,1), (true,18)]), ([(false,11), (true,4), (false,1), (true,8), (false,15)],[(false,3), (true,21)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,1), (false,1), (true,18), (false,1)]), ([(false,12), (true,11), (false,17)],[(false,3), (true,14), (false,1), (true,4), (false,1)]), ([(false,11), (true,12), (false,17)],[(false,3), (true,10), (false,1), (true,9)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,12), (false,1), (true,7)]), ([(false,11), (true,13), (false,16)],[(false,4), (true,9), (false,1), (true,9), (false,1)]), ([(false,12), (true,11), (false,17)],[(false,3), (true,2), (false,1), (true,17)]), ([(false,11), (true,12), (false,17)],[(false,4), (true,17), (false,1), (true,1)]), ([(false,11), (true,1), (false,1), (true,11), (false,15)],[(false,4), (true,20)]), ([(false,12), (true,12), (false,16)],[(false,4), (true,17), (false,1), (true,2)]), ([(false,11), (true,12), (false,17)],[(false,2), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,3), (true,10), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,7), (false,1), (true,12), (false,1)]), ([(false,12), (true,11), (false,17)],[(false,3), (true,20)]), ([(false,11), (true,12), (false,17)],[(false,3), (true,16), (false,1), (true,3)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,18), (false,1), (true,1)]), ([(false,11), (true,13), (false,16)],[(false,4), (true,14), (false,1), (true,5)]), ([(false,12), (true,11), (false,17)],[(false,3), (true,8), (false,1), (true,11)]), ([(false,11), (true,12), (false,17)],[(false,3), (true,4), (false,1), (true,15)]), ([(false,11), (true,7), (false,1), (true,5), (false,15)],[(false,4), (true,20)]), ([(false,11), (true,13), (false,16)],[(false,4), (true,3), (false,1), (true,15), (false,1)])]
def data (s : Bool) (g : Fin 26) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 26) : Prop :=
  let i := source s g
  let k := size 1645 i-literalTail i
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
    actualRunCap (size 1645 (source false g)) (size 1645 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 26,
    slots g*cap g-(1645-size 1645 g-size 1645 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 26) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_26_103_202_band : GridSpan 26 103 202 (expected 26 103 202) := by
  have hr : expected 26 103 202 = 1645 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1645 (source false g)) (size 1645 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1645-size 1645 g-size 1645 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_26_103_202_band
end
end RectangularH3.Centered.FloorRoster.NewBand26_103_202
