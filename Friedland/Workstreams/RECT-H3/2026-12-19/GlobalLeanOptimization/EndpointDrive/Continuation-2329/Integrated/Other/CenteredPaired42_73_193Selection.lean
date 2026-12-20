import CenteredPairedBandHelpers
namespace RectangularH3.Centered.FloorRoster.NewBand42_73_193
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 42) : Nat := (#[19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20] : Array Nat)[i.val]!
def literalMask (i : Fin 42) : Nat := (#[35046396788672, 70367134089152, 32984275615680, 70350491090880, 52775484915584, 70092793053056, 35179003903872, 68167573962624, 35147865390976, 52774411173632, 34907347222272, 70364449734400, 34080566017792, 70355859799808, 30782031134208, 70330089995776, 26379689655808, 70291435290112, 35147865390976, 70367671484288, 140727825727424, 35046396788672, 70367134089152, 32984275615680, 70350491090880, 52775484915584, 70092793053056, 35179003903872, 68167573962624, 35147865390976, 52774411173632, 34907347222272, 70364449734400, 34080566017792, 70355859799808, 30782031134208, 70330089995776, 26379689655808, 70291435290112, 35147865390976, 70367671484288, 140727825727424] : Array Nat)[i.val]!
def literalDiff (i : Fin 42) : Nat := size 1934 i + size 1934 (succ i) - 73

def actualPlan : Plan 42 73 1934 where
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
def slots (g : Fin 42) : Nat := 193-(size 1934 g+size 1934 (pred g))
def cap (g : Fin 42) : Nat := 73-size 1934 g

private theorem hc : ∀ g : Fin 42, size 1934 g + size 1934 (pred g)≤193 := by decide +kernel
private abbrev Bs (g : Fin 42) := actualPlan.cyclicBanks (c:=193) ha hn hc g
private theorem hp : ∀ g, size 1934 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1934 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,7), (false,19)],[(true,4), (false,16)]), ([(true,6), (false,21)],[(true,3), (false,3), (true,1), (false,13)]), ([(true,6), (false,21)],[(true,2), (false,8), (true,1), (false,7), (true,1)]), ([(true,6), (false,21)],[(true,2), (false,1), (true,1), (false,15)]), ([(true,6), (false,21)],[(true,3), (false,11), (true,1), (false,3), (true,1)]), ([(true,6), (false,21)],[(true,3), (false,4), (true,1), (false,11)]), ([(true,7), (false,20)],[(true,3), (false,14), (true,1), (false,1)]), ([(true,7), (false,20)],[(true,3), (false,8), (true,1), (false,7)]), ([(true,7), (false,20)],[(true,3), (false,2), (true,1), (false,12), (true,1)]), ([(true,7), (false,20)],[(true,4), (false,10), (true,1), (false,4)]), ([(true,7), (false,20)],[(true,4), (false,4), (true,1), (false,9), (true,1)]), ([(true,8), (false,19)],[(true,4), (false,13), (true,1), (false,1)]), ([(true,8), (false,19)],[(true,4), (false,7), (true,1), (false,6), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,14)]), ([(true,8), (false,19)],[(true,5), (false,8), (true,1), (false,4), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,1), (true,1), (false,12)]), ([(true,9), (false,18)],[(true,5), (false,10), (true,1), (false,2), (true,1)]), ([(true,9), (false,18)],[(true,5), (false,3), (true,1), (false,10)]), ([(true,9), (false,18)],[(true,6), (false,10), (true,1), (false,1), (true,1)]), ([(true,9), (false,18)],[(true,6), (false,3), (true,1), (false,9)]), ([(true,7), (false,20)],[(true,4), (false,4), (true,1), (false,9), (true,1)]), ([(true,7), (false,19)],[(true,4), (false,16)]), ([(true,6), (false,21)],[(true,3), (false,3), (true,1), (false,13)]), ([(true,6), (false,21)],[(true,2), (false,8), (true,1), (false,7), (true,1)]), ([(true,6), (false,21)],[(true,2), (false,1), (true,1), (false,15)]), ([(true,6), (false,21)],[(true,3), (false,11), (true,1), (false,3), (true,1)]), ([(true,6), (false,21)],[(true,3), (false,4), (true,1), (false,11)]), ([(true,7), (false,20)],[(true,3), (false,14), (true,1), (false,1)]), ([(true,7), (false,20)],[(true,3), (false,8), (true,1), (false,7)]), ([(true,7), (false,20)],[(true,3), (false,2), (true,1), (false,12), (true,1)]), ([(true,7), (false,20)],[(true,4), (false,10), (true,1), (false,4)]), ([(true,7), (false,20)],[(true,4), (false,4), (true,1), (false,9), (true,1)]), ([(true,8), (false,19)],[(true,4), (false,13), (true,1), (false,1)]), ([(true,8), (false,19)],[(true,4), (false,7), (true,1), (false,6), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,14)]), ([(true,8), (false,19)],[(true,5), (false,8), (true,1), (false,4), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,1), (true,1), (false,12)]), ([(true,9), (false,18)],[(true,5), (false,10), (true,1), (false,2), (true,1)]), ([(true,9), (false,18)],[(true,5), (false,3), (true,1), (false,10)]), ([(true,9), (false,18)],[(true,6), (false,10), (true,1), (false,1), (true,1)]), ([(true,9), (false,18)],[(true,6), (false,3), (true,1), (false,9)]), ([(true,7), (false,20)],[(true,4), (false,4), (true,1), (false,9), (true,1)])]
def secondaryData : Array Bands := #[([(false,7), (true,12), (false,8)],[(false,4), (true,4), (false,1), (true,9), (false,1)]), ([(false,7), (true,13), (false,6)],[(false,4), (true,16)]), ([(false,6), (true,14), (false,7)],[(false,3), (true,3), (false,1), (true,13)]), ([(false,6), (true,13), (false,8)],[(false,2), (true,8), (false,1), (true,7), (false,1)]), ([(false,6), (true,13), (false,8)],[(false,2), (true,1), (false,1), (true,15)]), ([(false,6), (true,13), (false,8)],[(false,3), (true,11), (false,1), (true,3), (false,1)]), ([(false,6), (true,13), (false,8)],[(false,3), (true,4), (false,1), (true,11)]), ([(false,7), (true,12), (false,8)],[(false,3), (true,14), (false,1), (true,1)]), ([(false,7), (true,12), (false,8)],[(false,3), (true,8), (false,1), (true,7)]), ([(false,7), (true,12), (false,8)],[(false,3), (true,2), (false,1), (true,12), (false,1)]), ([(false,7), (true,12), (false,8)],[(false,4), (true,10), (false,1), (true,4)]), ([(false,7), (true,12), (false,8)],[(false,4), (true,4), (false,1), (true,9), (false,1)]), ([(false,8), (true,11), (false,8)],[(false,4), (true,13), (false,1), (true,1)]), ([(false,8), (true,11), (false,8)],[(false,4), (true,7), (false,1), (true,6), (false,1)]), ([(false,8), (true,11), (false,8)],[(false,5), (true,14)]), ([(false,8), (true,11), (false,8)],[(false,5), (true,8), (false,1), (true,4), (false,1)]), ([(false,8), (true,11), (false,8)],[(false,5), (true,1), (false,1), (true,12)]), ([(false,9), (true,10), (false,8)],[(false,5), (true,10), (false,1), (true,2), (false,1)]), ([(false,9), (true,10), (false,8)],[(false,5), (true,3), (false,1), (true,10)]), ([(false,9), (true,10), (false,8)],[(false,6), (true,10), (false,1), (true,1), (false,1)]), ([(false,9), (true,10), (false,8)],[(false,6), (true,3), (false,1), (true,9)]), ([(false,7), (true,12), (false,8)],[(false,4), (true,4), (false,1), (true,9), (false,1)]), ([(false,7), (true,13), (false,6)],[(false,4), (true,16)]), ([(false,6), (true,14), (false,7)],[(false,3), (true,3), (false,1), (true,13)]), ([(false,6), (true,13), (false,8)],[(false,2), (true,8), (false,1), (true,7), (false,1)]), ([(false,6), (true,13), (false,8)],[(false,2), (true,1), (false,1), (true,15)]), ([(false,6), (true,13), (false,8)],[(false,3), (true,11), (false,1), (true,3), (false,1)]), ([(false,6), (true,13), (false,8)],[(false,3), (true,4), (false,1), (true,11)]), ([(false,7), (true,12), (false,8)],[(false,3), (true,14), (false,1), (true,1)]), ([(false,7), (true,12), (false,8)],[(false,3), (true,8), (false,1), (true,7)]), ([(false,7), (true,12), (false,8)],[(false,3), (true,2), (false,1), (true,12), (false,1)]), ([(false,7), (true,12), (false,8)],[(false,4), (true,10), (false,1), (true,4)]), ([(false,7), (true,12), (false,8)],[(false,4), (true,4), (false,1), (true,9), (false,1)]), ([(false,8), (true,11), (false,8)],[(false,4), (true,13), (false,1), (true,1)]), ([(false,8), (true,11), (false,8)],[(false,4), (true,7), (false,1), (true,6), (false,1)]), ([(false,8), (true,11), (false,8)],[(false,5), (true,14)]), ([(false,8), (true,11), (false,8)],[(false,5), (true,8), (false,1), (true,4), (false,1)]), ([(false,8), (true,11), (false,8)],[(false,5), (true,1), (false,1), (true,12)]), ([(false,9), (true,10), (false,8)],[(false,5), (true,10), (false,1), (true,2), (false,1)]), ([(false,9), (true,10), (false,8)],[(false,5), (true,3), (false,1), (true,10)]), ([(false,9), (true,10), (false,8)],[(false,6), (true,10), (false,1), (true,1), (false,1)]), ([(false,9), (true,10), (false,8)],[(false,6), (true,3), (false,1), (true,9)])]
def data (s : Bool) (g : Fin 42) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 42) : Prop :=
  let i := source s g
  let k := size 1934 i-literalTail i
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
    actualRunCap (size 1934 (source false g)) (size 1934 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 42,
    slots g*cap g-(1934-size 1934 g-size 1934 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 42) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_42_73_193_band : GridSpan 42 73 193 (expected 42 73 193) := by
  have hr : expected 42 73 193 = 1934 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1934 (source false g)) (size 1934 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1934-size 1934 g-size 1934 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_42_73_193_band
end
end RectangularH3.Centered.FloorRoster.NewBand42_73_193
