import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand46_98_267
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 46) : Nat := (#[29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29] : Array Nat)[i.val]!
def literalMask (i : Fin 46) : Nat := (#[9223363241298098176, 18446708890411202560, 18446445007620536320, 18442222882969876480, 18374668888559319040, 17293804977990400000, 9223345649649448960, 18446594541201913856, 18444483478876583936, 18410706481671305216, 17870274526386845696, 9223363241835493376, 9223292873091316736, 9222237341928651776, 9205348843326012416, 8935132865683782656, 16140892269476576256, 9223350047695961088, 9223086164905294848, 9218864040254635008, 9151310045844077568, 8070446135275158528, 18446739676736781312, 18446704492364692992, 18446176726783360512, 9214360440627265024, 9079252451806150144, 6917524630668312064, 18446737477713526272, 18446671507015859712, 18445615975853194752, 18428727477250555392, 18158511499608325632, 13835055857332649472, 18446737477713526528, 18446671507015859968, 18445615975853195008, 18428727477250555648, 18158511499608325888, 13835055857332649728, 9223362142323867392, 9223230200928534272, 9221119138603204352, 18428728576762183424, 18446739676736781312, 18446726482060377088] : Array Nat)[i.val]!
def literalDiff (i : Fin 46) : Nat := size 2943 i + size 2943 (succ i) - 98

def actualPlan : Plan 46 98 2943 where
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

private theorem ha : 4 ≤ 46 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 46) : Fin 46 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 46) : Fin 46 := reverse g ⟨0,by decide⟩
def slots (g : Fin 46) : Nat := 267-(size 2943 g+size 2943 (pred g))
def cap (g : Fin 46) : Nat := 98-size 2943 g

private theorem hc : ∀ g : Fin 46, size 2943 g + size 2943 (pred g)≤267 := by decide +kernel
private abbrev Bs (g : Fin 46) := actualPlan.cyclicBanks (c:=267) ha hn hc g
private theorem hp : ∀ g, size 2943 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 2943 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,10), (false,24)],[(true,8), (false,22)]), ([(true,10), (false,25)],[(true,9), (false,20)]), ([(true,11), (false,8), (true,1), (false,14)],[(true,9), (false,20)]), ([(true,11), (false,23)],[(true,11), (false,19)]), ([(true,11), (false,23)],[(true,10), (false,4), (true,1), (false,15)]), ([(true,11), (false,23)],[(true,10), (false,8), (true,1), (false,11)]), ([(true,11), (false,23)],[(true,10), (false,12), (true,1), (false,7)]), ([(true,11), (false,23)],[(true,10), (false,16), (true,1), (false,3)]), ([(true,11), (false,23)],[(true,9), (false,1), (true,1), (false,18), (true,1)]), ([(true,11), (false,23)],[(true,9), (false,4), (true,1), (false,16)]), ([(true,11), (false,23)],[(true,9), (false,8), (true,1), (false,12)]), ([(true,11), (false,23)],[(true,9), (false,12), (true,1), (false,8)]), ([(true,11), (false,23)],[(true,9), (false,16), (true,1), (false,4)]), ([(true,11), (false,23)],[(true,9), (false,20), (true,1)]), ([(true,10), (false,24)],[(true,9), (false,3), (true,1), (false,16), (true,1)]), ([(true,10), (false,24)],[(true,9), (false,7), (true,1), (false,12), (true,1)]), ([(true,10), (false,24)],[(true,9), (false,11), (true,1), (false,8), (true,1)]), ([(true,10), (false,24)],[(true,9), (false,15), (true,1), (false,4), (true,1)]), ([(true,10), (false,24)],[(true,9), (false,18), (true,1), (false,2)]), ([(true,10), (false,24)],[(true,8), (false,2), (true,1), (false,18), (true,1)]), ([(true,10), (false,24)],[(true,8), (false,6), (true,1), (false,14), (true,1)]), ([(true,10), (false,24)],[(true,8), (false,10), (true,1), (false,10), (true,1)]), ([(true,10), (false,24)],[(true,8), (false,14), (true,1), (false,6), (true,1)]), ([(true,10), (false,24)],[(true,8), (false,18), (true,1), (false,2), (true,1)]), ([(true,10), (false,24)],[(true,8), (false,22)]), ([(true,9), (false,25)],[(true,8), (false,3), (true,1), (false,18)]), ([(true,9), (false,25)],[(true,8), (false,7), (true,1), (false,14)]), ([(true,9), (false,25)],[(true,8), (false,11), (true,1), (false,9), (true,1)]), ([(true,9), (false,25)],[(true,8), (false,15), (true,1), (false,5), (true,1)]), ([(true,9), (false,25)],[(true,8), (false,19), (true,1), (false,1), (true,1)]), ([(true,9), (false,25)],[(true,7), (false,1), (true,1), (false,21)]), ([(true,9), (false,25)],[(true,7), (false,5), (true,1), (false,17)]), ([(true,9), (false,25)],[(true,7), (false,9), (true,1), (false,13)]), ([(true,9), (false,25)],[(true,7), (false,13), (true,1), (false,9)]), ([(true,9), (false,25)],[(true,7), (false,17), (true,1), (false,5)]), ([(true,9), (false,25)],[(true,7), (false,21), (true,1), (false,1)]), ([(true,8), (false,26)],[(true,7), (false,1), (true,1), (false,21)]), ([(true,8), (false,26)],[(true,7), (false,5), (true,1), (false,17)]), ([(true,8), (false,26)],[(true,7), (false,9), (true,1), (false,13)]), ([(true,8), (false,26)],[(true,7), (false,13), (true,1), (false,9)]), ([(true,8), (false,26)],[(true,7), (false,17), (true,1), (false,5)]), ([(true,8), (false,26)],[(true,7), (false,21), (true,1), (false,1)]), ([(true,8), (false,26)],[(true,6), (false,3), (true,1), (false,19), (true,1)]), ([(true,8), (false,26)],[(true,6), (false,7), (true,1), (false,15), (true,1)]), ([(true,8), (false,26)],[(true,6), (false,11), (true,1), (false,11), (true,1)]), ([(true,8), (false,26)],[(true,6), (false,14), (true,1), (false,9)])]
def secondaryData : Array Bands := #[([(false,8), (true,22), (false,4)],[(false,6), (true,14), (false,1), (true,9)]), ([(false,10), (true,20), (false,4)],[(false,8), (true,22)]), ([(false,10), (true,19), (false,6)],[(false,9), (true,20)]), ([(false,11), (true,8), (false,1), (true,9), (false,5)],[(false,9), (true,20)]), ([(false,11), (true,19), (false,4)],[(false,11), (true,19)]), ([(false,11), (true,19), (false,4)],[(false,10), (true,4), (false,1), (true,15)]), ([(false,11), (true,19), (false,4)],[(false,10), (true,8), (false,1), (true,11)]), ([(false,11), (true,19), (false,4)],[(false,10), (true,12), (false,1), (true,7)]), ([(false,11), (true,19), (false,4)],[(false,10), (true,16), (false,1), (true,3)]), ([(false,11), (true,19), (false,4)],[(false,9), (true,1), (false,1), (true,18), (false,1)]), ([(false,11), (true,19), (false,4)],[(false,9), (true,4), (false,1), (true,16)]), ([(false,11), (true,19), (false,4)],[(false,9), (true,8), (false,1), (true,12)]), ([(false,11), (true,19), (false,4)],[(false,9), (true,12), (false,1), (true,8)]), ([(false,11), (true,19), (false,4)],[(false,9), (true,16), (false,1), (true,4)]), ([(false,11), (true,19), (false,4)],[(false,9), (true,20), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,9), (true,3), (false,1), (true,16), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,9), (true,7), (false,1), (true,12), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,9), (true,11), (false,1), (true,8), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,9), (true,15), (false,1), (true,4), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,9), (true,18), (false,1), (true,2)]), ([(false,10), (true,20), (false,4)],[(false,8), (true,2), (false,1), (true,18), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,8), (true,6), (false,1), (true,14), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,8), (true,10), (false,1), (true,10), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,8), (true,14), (false,1), (true,6), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,8), (true,18), (false,1), (true,2), (false,1)]), ([(false,10), (true,20), (false,4)],[(false,8), (true,22)]), ([(false,9), (true,21), (false,4)],[(false,8), (true,3), (false,1), (true,18)]), ([(false,9), (true,21), (false,4)],[(false,8), (true,7), (false,1), (true,14)]), ([(false,9), (true,21), (false,4)],[(false,8), (true,11), (false,1), (true,9), (false,1)]), ([(false,9), (true,21), (false,4)],[(false,8), (true,15), (false,1), (true,5), (false,1)]), ([(false,9), (true,21), (false,4)],[(false,8), (true,19), (false,1), (true,1), (false,1)]), ([(false,9), (true,21), (false,4)],[(false,7), (true,1), (false,1), (true,21)]), ([(false,9), (true,21), (false,4)],[(false,7), (true,5), (false,1), (true,17)]), ([(false,9), (true,21), (false,4)],[(false,7), (true,9), (false,1), (true,13)]), ([(false,9), (true,21), (false,4)],[(false,7), (true,13), (false,1), (true,9)]), ([(false,9), (true,21), (false,4)],[(false,7), (true,17), (false,1), (true,5)]), ([(false,9), (true,21), (false,4)],[(false,7), (true,21), (false,1), (true,1)]), ([(false,8), (true,22), (false,4)],[(false,7), (true,1), (false,1), (true,21)]), ([(false,8), (true,22), (false,4)],[(false,7), (true,5), (false,1), (true,17)]), ([(false,8), (true,22), (false,4)],[(false,7), (true,9), (false,1), (true,13)]), ([(false,8), (true,22), (false,4)],[(false,7), (true,13), (false,1), (true,9)]), ([(false,8), (true,22), (false,4)],[(false,7), (true,17), (false,1), (true,5)]), ([(false,8), (true,22), (false,4)],[(false,7), (true,21), (false,1), (true,1)]), ([(false,8), (true,22), (false,4)],[(false,6), (true,3), (false,1), (true,19), (false,1)]), ([(false,8), (true,22), (false,4)],[(false,6), (true,7), (false,1), (true,15), (false,1)]), ([(false,8), (true,22), (false,4)],[(false,6), (true,11), (false,1), (true,11), (false,1)])]
def data (s : Bool) (g : Fin 46) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 46) : Prop :=
  let i := source s g
  let k := size 2943 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 46) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 46, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 46, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 46) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 46) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 46,
    actualRunCap (size 2943 (source false g)) (size 2943 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 46,
    slots g*cap g-(2943-size 2943 g-size 2943 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 46) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_46_98_267_band : GridSpan 46 98 267 (expected 46 98 267) := by
  have hr : expected 46 98 267 = 2943 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 2943 (source false g)) (size 2943 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(2943-size 2943 g-size 2943 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_46_98_267_band
end
end RectangularH3.Centered.FloorRoster.NewBand46_98_267
