import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand26_103_204
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 26) : Nat := (#[24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24] : Array Nat)[i.val]!
def literalMask (i : Fin 26) : Nat := (#[9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328, 9218859641151158272, 18444483477819619328] : Array Nat)[i.val]!
def literalDiff (i : Fin 26) : Nat := size 1651 i + size 1651 (succ i) - 103

def actualPlan : Plan 26 103 1651 where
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
def slots (g : Fin 26) : Nat := 204-(size 1651 g+size 1651 (pred g))
def cap (g : Fin 26) : Nat := 103-size 1651 g

private theorem hc : ∀ g : Fin 26, size 1651 g + size 1651 (pred g)≤204 := by decide +kernel
private abbrev Bs (g : Fin 26) := actualPlan.cyclicBanks (c:=204) ha hn hc g
private theorem hp : ∀ g, size 1651 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1651 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)]), ([(true,11), (false,28)],[(true,4), (false,9), (true,1), (false,10)]), ([(true,11), (false,29)],[(true,3), (false,8), (true,1), (false,12)])]
def secondaryData : Array Bands := #[([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)]), ([(false,11), (true,13), (false,16)],[(false,3), (true,8), (false,1), (true,12)]), ([(false,11), (true,13), (false,15)],[(false,4), (true,9), (false,1), (true,10)])]
def data (s : Bool) (g : Fin 26) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 26) : Prop :=
  let i := source s g
  let k := size 1651 i-literalTail i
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

def capAt (g : Fin 26) : Bool :=
  actualRunCap (size 1651 (source false g)) (size 1651 (source true g))
    (slots g) (cap g) (dataRuns false g) (dataRuns true g)

def rowKey (g : Fin 26) :=
   (size 1651 (source false g), size 1651 (source true g),
    slots g, cap g, literalDiff (source false g), literalDiff (source true g),
    data false g, data true g)

theorem cap_of_key (g h : Fin 26) (e : rowKey g = rowKey h) :
    capAt g = capAt h := by
  simpa only [rowKey, capAt, dataRuns] using
    congrArg (fun k => actualRunCap k.1 k.2.1 k.2.2.1 k.2.2.2.1
      (ticketRuns k.2.2.2.2.1 false 0 0 k.2.2.2.2.2.2.1.1 ++
        ticketRuns k.2.2.2.2.1 false 0 0 k.2.2.2.2.2.2.1.2)
      (ticketRuns k.2.2.2.2.2.1 false 0 0 k.2.2.2.2.2.2.2.1 ++
        ticketRuns k.2.2.2.2.2.1 false 0 0 k.2.2.2.2.2.2.2.2)) e

end
end RectangularH3.Centered.FloorRoster.NewBand26_103_204
