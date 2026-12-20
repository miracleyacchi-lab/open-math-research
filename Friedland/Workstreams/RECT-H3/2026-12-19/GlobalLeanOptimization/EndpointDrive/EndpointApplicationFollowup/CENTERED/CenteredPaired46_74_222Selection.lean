import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand46_74_222
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 46) : Nat := (#[22, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23, 22, 23, 23] : Array Nat)[i.val]!
def literalMask (i : Fin 46) : Nat := (#[281328952016640, 281466390970240, 140664482299648, 281457805229568, 281436326199168, 280920934317824, 562872652398080, 140183441768320, 277072643620608, 562391616060928, 136335151071104, 246286318042880, 558543325363712, 246286313848704, 281466395164544, 562941369777664, 140731050098560, 281436330393472, 562941371874816, 140700985327488, 281195812224896, 562872652398336, 281197955514240, 136335155265408, 562391616061184, 279273810165632, 105548829687680, 558543325363968, 105550972977024, 140731054292864, 562941369777920, 281472833421184, 140700989521792, 562941371875072, 281464243486656, 140460471353216, 562945666840320, 140597906112448, 279273814359936, 562945666825984, 139635833438144, 263880651571072, 562945666711296, 131939252043712, 281472837615488, 527761294753536] : Array Nat)[i.val]!
def literalDiff (i : Fin 46) : Nat := size 2223 i + size 2223 (succ i) - 74

def actualPlan : Plan 46 74 2223 where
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
def slots (g : Fin 46) : Nat := 222-(size 2223 g+size 2223 (pred g))
def cap (g : Fin 46) : Nat := 74-size 2223 g

private theorem hc : ∀ g : Fin 46, size 2223 g + size 2223 (pred g)≤222 := by decide +kernel
private abbrev Bs (g : Fin 46) := actualPlan.cyclicBanks (c:=222) ha hn hc g
private theorem hp : ∀ g, size 2223 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 2223 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,7), (false,18)],[(true,6), (false,17)]), ([(true,8), (false,18)],[(true,6), (false,13), (true,1), (false,3)]), ([(true,8), (false,18)],[(true,7), (false,4), (true,1), (false,10)]), ([(true,7), (false,19)],[(true,7), (false,15)]), ([(true,8), (false,17)],[(true,7), (false,4), (true,1), (false,10), (true,1)]), ([(true,9), (false,17)],[(true,8), (false,14), (true,1)]), ([(true,7), (false,19)],[(true,6), (false,3), (true,1), (false,12)]), ([(true,8), (false,17)],[(true,7), (false,7), (true,1), (false,8)]), ([(true,9), (false,17)],[(true,7), (false,3), (true,1), (false,12)]), ([(true,7), (false,19)],[(true,6), (false,7), (true,1), (false,7), (true,1)]), ([(true,8), (false,17)],[(true,7), (false,10), (true,1), (false,5)]), ([(true,9), (false,17)],[(true,7), (false,6), (true,1), (false,9)]), ([(true,7), (false,19)],[(true,6), (false,10), (true,1), (false,4), (true,1)]), ([(true,8), (false,17)],[(true,7), (false,13), (true,1), (false,2)]), ([(true,9), (false,17)],[(true,7), (false,9), (true,1), (false,6)]), ([(true,7), (false,19)],[(true,6), (false,13), (true,1), (false,2)]), ([(true,7), (false,18)],[(true,8), (false,15)]), ([(true,9), (false,12), (true,1), (false,4)],[(true,7), (false,16)]), ([(true,7), (false,19)],[(true,5), (false,1), (true,1), (false,14), (true,1)]), ([(true,7), (false,18)],[(true,7), (false,3), (true,1), (false,12)]), ([(true,9), (false,17)],[(true,7), (false,16)]), ([(true,7), (false,19)],[(true,5), (false,4), (true,1), (false,11), (true,1)]), ([(true,7), (false,18)],[(true,7), (false,6), (true,1), (false,9)]), ([(true,8), (false,18)],[(true,7), (false,3), (true,1), (false,12)]), ([(true,7), (false,19)],[(true,5), (false,7), (true,1), (false,9)]), ([(true,7), (false,18)],[(true,7), (false,10), (true,1), (false,4), (true,1)]), ([(true,8), (false,18)],[(true,7), (false,6), (true,1), (false,9)]), ([(true,7), (false,19)],[(true,5), (false,10), (true,1), (false,6)]), ([(true,7), (false,18)],[(true,7), (false,13), (true,1), (false,1), (true,1)]), ([(true,8), (false,18)],[(true,7), (false,9), (true,1), (false,6)]), ([(true,7), (false,19)],[(true,5), (false,14), (true,1), (false,1), (true,1)]), ([(true,7), (false,18)],[(true,6), (false,1), (true,1), (false,14), (true,1)]), ([(true,8), (false,13), (true,1), (false,4)],[(true,7), (false,16)]), ([(true,7), (false,19)],[(true,5), (false,17)]), ([(true,7), (false,18)],[(true,6), (false,4), (true,1), (false,11), (true,1)]), ([(true,8), (false,18)],[(true,7), (false,16)]), ([(true,6), (false,20)],[(true,5), (false,2), (true,1), (false,14)]), ([(true,7), (false,18)],[(true,6), (false,7), (true,1), (false,8), (true,1)]), ([(true,8), (false,3), (true,1), (false,14)],[(true,6), (false,17)]), ([(true,6), (false,20)],[(true,5), (false,6), (true,1), (false,9), (true,1)]), ([(true,7), (false,18)],[(true,6), (false,10), (true,1), (false,6)]), ([(true,8), (false,6), (true,1), (false,11)],[(true,6), (false,17)]), ([(true,6), (false,20)],[(true,5), (false,9), (true,1), (false,6), (true,1)]), ([(true,7), (false,18)],[(true,6), (false,13), (true,1), (false,3)]), ([(true,8), (false,9), (true,1), (false,8)],[(true,6), (false,17)]), ([(true,6), (false,20)],[(true,5), (false,12), (true,1), (false,3), (true,1)])]
def secondaryData : Array Bands := #[([(false,6), (true,16), (false,4)],[(false,5), (true,12), (false,1), (true,3), (false,1)]), ([(false,7), (true,16), (false,2)],[(false,6), (true,17)]), ([(false,8), (true,15), (false,3)],[(false,6), (true,13), (false,1), (true,3)]), ([(false,8), (true,14), (false,4)],[(false,7), (true,4), (false,1), (true,10)]), ([(false,7), (true,15), (false,4)],[(false,7), (true,15)]), ([(false,8), (true,15), (false,2)],[(false,7), (true,4), (false,1), (true,10), (false,1)]), ([(false,9), (true,14), (false,3)],[(false,8), (true,14), (false,1)]), ([(false,7), (true,15), (false,4)],[(false,6), (true,3), (false,1), (true,12)]), ([(false,8), (true,15), (false,2)],[(false,7), (true,7), (false,1), (true,8)]), ([(false,9), (true,14), (false,3)],[(false,7), (true,3), (false,1), (true,12)]), ([(false,7), (true,15), (false,4)],[(false,6), (true,7), (false,1), (true,7), (false,1)]), ([(false,8), (true,15), (false,2)],[(false,7), (true,10), (false,1), (true,5)]), ([(false,9), (true,14), (false,3)],[(false,7), (true,6), (false,1), (true,9)]), ([(false,7), (true,15), (false,4)],[(false,6), (true,10), (false,1), (true,4), (false,1)]), ([(false,8), (true,15), (false,2)],[(false,7), (true,13), (false,1), (true,2)]), ([(false,9), (true,14), (false,3)],[(false,7), (true,9), (false,1), (true,6)]), ([(false,7), (true,15), (false,4)],[(false,6), (true,13), (false,1), (true,2)]), ([(false,7), (true,16), (false,2)],[(false,8), (true,15)]), ([(false,9), (true,12), (false,1), (true,1), (false,3)],[(false,7), (true,16)]), ([(false,7), (true,15), (false,4)],[(false,5), (true,1), (false,1), (true,14), (false,1)]), ([(false,7), (true,16), (false,2)],[(false,7), (true,3), (false,1), (true,12)]), ([(false,9), (true,14), (false,3)],[(false,7), (true,16)]), ([(false,7), (true,15), (false,4)],[(false,5), (true,4), (false,1), (true,11), (false,1)]), ([(false,7), (true,16), (false,2)],[(false,7), (true,6), (false,1), (true,9)]), ([(false,8), (true,15), (false,3)],[(false,7), (true,3), (false,1), (true,12)]), ([(false,7), (true,15), (false,4)],[(false,5), (true,7), (false,1), (true,9)]), ([(false,7), (true,16), (false,2)],[(false,7), (true,10), (false,1), (true,4), (false,1)]), ([(false,8), (true,15), (false,3)],[(false,7), (true,6), (false,1), (true,9)]), ([(false,7), (true,15), (false,4)],[(false,5), (true,10), (false,1), (true,6)]), ([(false,7), (true,16), (false,2)],[(false,7), (true,13), (false,1), (true,1), (false,1)]), ([(false,8), (true,15), (false,3)],[(false,7), (true,9), (false,1), (true,6)]), ([(false,7), (true,15), (false,4)],[(false,5), (true,14), (false,1), (true,1), (false,1)]), ([(false,7), (true,16), (false,2)],[(false,6), (true,1), (false,1), (true,14), (false,1)]), ([(false,8), (true,13), (false,1), (true,1), (false,3)],[(false,7), (true,16)]), ([(false,7), (true,15), (false,4)],[(false,5), (true,17)]), ([(false,7), (true,16), (false,2)],[(false,6), (true,4), (false,1), (true,11), (false,1)]), ([(false,8), (true,15), (false,3)],[(false,7), (true,16)]), ([(false,6), (true,16), (false,4)],[(false,5), (true,2), (false,1), (true,14)]), ([(false,7), (true,16), (false,2)],[(false,6), (true,7), (false,1), (true,8), (false,1)]), ([(false,8), (true,3), (false,1), (true,11), (false,3)],[(false,6), (true,17)]), ([(false,6), (true,16), (false,4)],[(false,5), (true,6), (false,1), (true,9), (false,1)]), ([(false,7), (true,16), (false,2)],[(false,6), (true,10), (false,1), (true,6)]), ([(false,8), (true,6), (false,1), (true,8), (false,3)],[(false,6), (true,17)]), ([(false,6), (true,16), (false,4)],[(false,5), (true,9), (false,1), (true,6), (false,1)]), ([(false,7), (true,16), (false,2)],[(false,6), (true,13), (false,1), (true,3)]), ([(false,8), (true,9), (false,1), (true,5), (false,3)],[(false,6), (true,17)])]
def data (s : Bool) (g : Fin 46) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 46) : Prop :=
  let i := source s g
  let k := size 2223 i-literalTail i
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
    actualRunCap (size 2223 (source false g)) (size 2223 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 46,
    slots g*cap g-(2223-size 2223 g-size 2223 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 46) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_46_74_222_band : GridSpan 46 74 222 (expected 46 74 222) := by
  have hr : expected 46 74 222 = 2223 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 2223 (source false g)) (size 2223 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(2223-size 2223 g-size 2223 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_46_74_222_band
end
end RectangularH3.Centered.FloorRoster.NewBand46_74_222
