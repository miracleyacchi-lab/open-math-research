import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand26_103_247
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 26) : Nat := (#[33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34] : Array Nat)[i.val]!
def literalMask (i : Fin 26) : Nat := (#[295143392792222367488, 147573873433429147392, 110680455654754221568, 147285713426021613056, 295145644592036052480, 295147878799663693312, 290536201577329327616, 147501877412042374656, 147573372056126881280, 73786941119056051712, 146421013501473455104, 295138880396501974016, 147573794268591946752, 285924497966715894784, 147429802225818401792, 295146744103663827968, 73786905934683962368, 293994948498963822592, 295138862804315928576, 147573776676405901312, 138350510192667392000, 147501824635484239872, 295147271869245159424, 147573899821708213248, 258254399456927546368, 590295660842304142848] : Array Nat)[i.val]!
def literalDiff (i : Fin 26) : Nat := size 1769 i + size 1769 (succ i) - 103

def actualPlan : Plan 26 103 1769 where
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
def slots (g : Fin 26) : Nat := 247-(size 1769 g+size 1769 (pred g))
def cap (g : Fin 26) : Nat := 103-size 1769 g

private theorem hc : ∀ g : Fin 26, size 1769 g + size 1769 (pred g)≤247 := by decide +kernel
private abbrev Bs (g : Fin 26) := actualPlan.cyclicBanks (c:=247) ha hn hc g
private theorem hp : ∀ g, size 1769 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1769 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,10), (false,25)],[(true,9), (false,21), (true,1), (false,2)]), ([(true,9), (false,26)],[(true,8), (false,4), (true,1), (false,21)]), ([(true,8), (false,27)],[(true,8), (false,9), (true,1), (false,15)]), ([(true,8), (false,27)],[(true,8), (false,3), (true,1), (false,20), (true,1)]), ([(true,9), (false,26)],[(true,8), (false,22), (true,1), (false,1), (true,1)]), ([(true,9), (false,26)],[(true,8), (false,15), (true,1), (false,8), (true,1)]), ([(true,9), (false,26)],[(true,8), (false,8), (true,1), (false,16)]), ([(true,9), (false,26)],[(true,8), (false,1), (true,1), (false,23)]), ([(true,9), (false,26)],[(true,9), (false,18), (true,1), (false,5)]), ([(true,9), (false,26)],[(true,9), (false,12), (true,1), (false,10), (true,1)]), ([(true,9), (false,26)],[(true,9), (false,5), (true,1), (false,17), (true,1)]), ([(true,9), (false,26)],[(true,10), (false,21), (true,2)]), ([(true,10), (false,25)],[(true,9), (false,16), (true,1), (false,6), (true,1)]), ([(true,10), (false,25)],[(true,9), (false,9), (true,1), (false,14)]), ([(true,10), (false,25)],[(true,9), (false,3), (true,1), (false,19), (true,1)]), ([(true,10), (false,25)],[(true,10), (false,18), (true,1), (false,4)]), ([(true,10), (false,25)],[(true,10), (false,12), (true,1), (false,9), (true,1)]), ([(true,10), (false,25)],[(true,10), (false,5), (true,1), (false,17)]), ([(true,10), (false,25)],[(true,11), (false,20), (true,2)]), ([(true,11), (false,24)],[(true,10), (false,15), (true,1), (false,7)]), ([(true,11), (false,24)],[(true,10), (false,8), (true,1), (false,14)]), ([(true,11), (false,24)],[(true,10), (false,2), (true,1), (false,19), (true,1)]), ([(true,11), (false,24)],[(true,11), (false,17), (true,1), (false,3), (true,1)]), ([(true,11), (false,24)],[(true,11), (false,10), (true,1), (false,10), (true,1)]), ([(true,11), (false,24)],[(true,11), (false,3), (true,1), (false,18)]), ([(true,10), (false,25)],[(true,9), (false,1), (true,1), (false,21), (true,1)])]
def secondaryData : Array Bands := #[([(false,10), (true,23), (false,2)],[(false,9), (true,1), (false,1), (true,21), (false,1)]), ([(false,10), (true,24), (false,1)],[(false,9), (true,21), (false,1), (true,2)]), ([(false,9), (true,25), (false,1)],[(false,8), (true,4), (false,1), (true,21)]), ([(false,8), (true,25), (false,2)],[(false,8), (true,9), (false,1), (true,15)]), ([(false,8), (true,25), (false,2)],[(false,8), (true,3), (false,1), (true,20), (false,1)]), ([(false,9), (true,24), (false,2)],[(false,8), (true,22), (false,1), (true,1), (false,1)]), ([(false,9), (true,24), (false,2)],[(false,8), (true,15), (false,1), (true,8), (false,1)]), ([(false,9), (true,24), (false,2)],[(false,8), (true,8), (false,1), (true,16)]), ([(false,9), (true,24), (false,2)],[(false,8), (true,1), (false,1), (true,23)]), ([(false,9), (true,24), (false,2)],[(false,9), (true,18), (false,1), (true,5)]), ([(false,9), (true,24), (false,2)],[(false,9), (true,12), (false,1), (true,10), (false,1)]), ([(false,9), (true,24), (false,2)],[(false,9), (true,5), (false,1), (true,17), (false,1)]), ([(false,9), (true,24), (false,2)],[(false,10), (true,21), (false,2)]), ([(false,10), (true,23), (false,2)],[(false,9), (true,16), (false,1), (true,6), (false,1)]), ([(false,10), (true,23), (false,2)],[(false,9), (true,9), (false,1), (true,14)]), ([(false,10), (true,23), (false,2)],[(false,9), (true,3), (false,1), (true,19), (false,1)]), ([(false,10), (true,23), (false,2)],[(false,10), (true,18), (false,1), (true,4)]), ([(false,10), (true,23), (false,2)],[(false,10), (true,12), (false,1), (true,9), (false,1)]), ([(false,10), (true,23), (false,2)],[(false,10), (true,5), (false,1), (true,17)]), ([(false,10), (true,23), (false,2)],[(false,11), (true,20), (false,2)]), ([(false,11), (true,22), (false,2)],[(false,10), (true,15), (false,1), (true,7)]), ([(false,11), (true,22), (false,2)],[(false,10), (true,8), (false,1), (true,14)]), ([(false,11), (true,22), (false,2)],[(false,10), (true,2), (false,1), (true,19), (false,1)]), ([(false,11), (true,22), (false,2)],[(false,11), (true,17), (false,1), (true,3), (false,1)]), ([(false,11), (true,22), (false,2)],[(false,11), (true,10), (false,1), (true,10), (false,1)]), ([(false,11), (true,22), (false,2)],[(false,11), (true,3), (false,1), (true,18)])]
def data (s : Bool) (g : Fin 26) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 26) : Prop :=
  let i := source s g
  let k := size 1769 i-literalTail i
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
    actualRunCap (size 1769 (source false g)) (size 1769 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 26,
    slots g*cap g-(1769-size 1769 g-size 1769 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 26) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_26_103_247_band : GridSpan 26 103 247 (expected 26 103 247) := by
  have hr : expected 26 103 247 = 1769 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1769 (source false g)) (size 1769 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1769-size 1769 g-size 1769 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_26_103_247_band
end
end RectangularH3.Centered.FloorRoster.NewBand26_103_247
