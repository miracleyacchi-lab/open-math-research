import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand26_103_240
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 26) : Nat := (#[31, 32, 32, 31, 32, 32, 32, 32, 31, 32, 32, 32, 32, 31, 32, 32, 31, 32, 32, 32, 32, 31, 32, 32, 32, 32] : Array Nat)[i.val]!
def literalMask (i : Fin 26) : Nat := (#[147573908611358784512, 147569431402157964288, 147572791509692446720, 110680429260032703488, 147573935001785300992, 295147817222717570048, 110680446854366231552, 138350545372744513536, 147573934999633656832, 142962248983357945856, 294571426839158324224, 147573943797876259840, 295143366399648332800, 147573908611358784512, 147569431402157964288, 147572791509692446720, 110680429260032703488, 147573935001785300992, 295147817222717570048, 110680446854366231552, 138350545372744513536, 147573934999633656832, 142962248983357945856, 294571426839158324224, 147573943797876259840, 295143366399648332800] : Array Nat)[i.val]!
def literalDiff (i : Fin 26) : Nat := size 1752 i + size 1752 (succ i) - 103

def actualPlan : Plan 26 103 1752 where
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
def slots (g : Fin 26) : Nat := 240-(size 1752 g+size 1752 (pred g))
def cap (g : Fin 26) : Nat := 103-size 1752 g

private theorem hc : ∀ g : Fin 26, size 1752 g + size 1752 (pred g)≤240 := by decide +kernel
private abbrev Bs (g : Fin 26) := actualPlan.cyclicBanks (c:=240) ha hn hc g
private theorem hp : ∀ g, size 1752 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1752 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,10), (false,11), (true,1), (false,13)],[(true,8), (false,24)]), ([(true,10), (false,26)],[(true,9), (false,7), (true,1), (false,15)]), ([(true,10), (false,26)],[(true,7), (false,2), (true,1), (false,21)]), ([(true,10), (false,25)],[(true,9), (false,8), (true,1), (false,14)]), ([(true,11), (false,25)],[(true,9), (false,5), (true,1), (false,16), (true,1)]), ([(true,10), (false,26)],[(true,9), (false,20), (true,1), (false,1)]), ([(true,11), (false,4), (true,1), (false,19)],[(true,9), (false,23)]), ([(true,10), (false,26)],[(true,8), (false,2), (true,1), (false,21)]), ([(true,10), (false,25)],[(true,9), (false,21), (true,1), (false,1)]), ([(true,11), (false,25)],[(true,9), (false,18), (true,1), (false,3), (true,1)]), ([(true,10), (false,12), (true,1), (false,13)],[(true,8), (false,23)]), ([(true,11), (false,24)],[(true,9), (false,18), (true,1), (false,4)]), ([(true,10), (false,26)],[(true,8), (false,15), (true,1), (false,8)]), ([(true,10), (false,11), (true,1), (false,13)],[(true,8), (false,24)]), ([(true,10), (false,26)],[(true,9), (false,7), (true,1), (false,15)]), ([(true,10), (false,26)],[(true,7), (false,2), (true,1), (false,21)]), ([(true,10), (false,25)],[(true,9), (false,8), (true,1), (false,14)]), ([(true,11), (false,25)],[(true,9), (false,5), (true,1), (false,16), (true,1)]), ([(true,10), (false,26)],[(true,9), (false,20), (true,1), (false,1)]), ([(true,11), (false,4), (true,1), (false,19)],[(true,9), (false,23)]), ([(true,10), (false,26)],[(true,8), (false,2), (true,1), (false,21)]), ([(true,10), (false,25)],[(true,9), (false,21), (true,1), (false,1)]), ([(true,11), (false,25)],[(true,9), (false,18), (true,1), (false,3), (true,1)]), ([(true,10), (false,12), (true,1), (false,13)],[(true,8), (false,23)]), ([(true,11), (false,24)],[(true,9), (false,18), (true,1), (false,4)]), ([(true,10), (false,26)],[(true,8), (false,15), (true,1), (false,8)])]
def secondaryData : Array Bands := #[([(false,10), (true,22), (false,4)],[(false,8), (true,15), (false,1), (true,8)]), ([(false,10), (true,11), (false,1), (true,10), (false,3)],[(false,8), (true,24)]), ([(false,10), (true,22), (false,4)],[(false,9), (true,7), (false,1), (true,15)]), ([(false,10), (true,21), (false,5)],[(false,7), (true,2), (false,1), (true,21)]), ([(false,10), (true,22), (false,3)],[(false,9), (true,8), (false,1), (true,14)]), ([(false,11), (true,21), (false,4)],[(false,9), (true,5), (false,1), (true,16), (false,1)]), ([(false,10), (true,21), (false,5)],[(false,9), (true,20), (false,1), (true,1)]), ([(false,11), (true,4), (false,1), (true,16), (false,3)],[(false,9), (true,23)]), ([(false,10), (true,22), (false,4)],[(false,8), (true,2), (false,1), (true,21)]), ([(false,10), (true,22), (false,3)],[(false,9), (true,21), (false,1), (true,1)]), ([(false,11), (true,21), (false,4)],[(false,9), (true,18), (false,1), (true,3), (false,1)]), ([(false,10), (true,12), (false,1), (true,8), (false,5)],[(false,8), (true,23)]), ([(false,11), (true,21), (false,3)],[(false,9), (true,18), (false,1), (true,4)]), ([(false,10), (true,22), (false,4)],[(false,8), (true,15), (false,1), (true,8)]), ([(false,10), (true,11), (false,1), (true,10), (false,3)],[(false,8), (true,24)]), ([(false,10), (true,22), (false,4)],[(false,9), (true,7), (false,1), (true,15)]), ([(false,10), (true,21), (false,5)],[(false,7), (true,2), (false,1), (true,21)]), ([(false,10), (true,22), (false,3)],[(false,9), (true,8), (false,1), (true,14)]), ([(false,11), (true,21), (false,4)],[(false,9), (true,5), (false,1), (true,16), (false,1)]), ([(false,10), (true,21), (false,5)],[(false,9), (true,20), (false,1), (true,1)]), ([(false,11), (true,4), (false,1), (true,16), (false,3)],[(false,9), (true,23)]), ([(false,10), (true,22), (false,4)],[(false,8), (true,2), (false,1), (true,21)]), ([(false,10), (true,22), (false,3)],[(false,9), (true,21), (false,1), (true,1)]), ([(false,11), (true,21), (false,4)],[(false,9), (true,18), (false,1), (true,3), (false,1)]), ([(false,10), (true,12), (false,1), (true,8), (false,5)],[(false,8), (true,23)]), ([(false,11), (true,21), (false,3)],[(false,9), (true,18), (false,1), (true,4)])]
def data (s : Bool) (g : Fin 26) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 26) : Prop :=
  let i := source s g
  let k := size 1752 i-literalTail i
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
    actualRunCap (size 1752 (source false g)) (size 1752 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 26,
    slots g*cap g-(1752-size 1752 g-size 1752 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 26) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_26_103_240_band : GridSpan 26 103 240 (expected 26 103 240) := by
  have hr : expected 26 103 240 = 1752 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1752 (source false g)) (size 1752 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1752-size 1752 g-size 1752 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_26_103_240_band
end
end RectangularH3.Centered.FloorRoster.NewBand26_103_240
