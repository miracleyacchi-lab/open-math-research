import CenteredPaired157Actual
namespace RectangularH3.Centered.FloorRoster.NewBand43_75_205
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 43) : Nat := (#[20, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 20] : Array Nat)[i.val]!
def literalMask (i : Fin 43) : Nat := (#[140733194173952, 70351566405376, 263874202828544, 136335148973824, 281195805933440, 281455651454848, 140735342968704, 131939249946560, 281195805933312, 281457797889792, 140728899468800, 281328949919232, 281449209003776, 140728900517632, 105548823396096, 279271660584832, 140460465061760, 281464241389504, 211104087146432, 279271660584704, 281397668347648, 140698834697728, 280366877244928, 140454022610688, 281436324101888, 140728900517760, 263878497795968, 138536319713152, 281404111847360, 140732121743296, 105548823396096, 139629387841280, 140733194403328, 272670295850496, 138529877262080, 281195805933312, 140698835746688, 281470683840384, 263880645279616, 139635831340992, 140702056972224, 281470683840256, 131932806446848] : Array Nat)[i.val]!
def literalDiff (i : Fin 43) : Nat := size 2060 i + size 2060 (succ i) - 75

def actualPlan : Plan 43 75 2060 where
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

private theorem ha : 4 ≤ 43 := by decide
private theorem hn : actualPlan.next = succ := rfl
def source (side : Bool) (g : Fin 43) : Fin 43 :=
  reverse g ⟨if side then 2 else 1, by cases side <;> decide⟩
def pred (g : Fin 43) : Fin 43 := reverse g ⟨0,by decide⟩
def slots (g : Fin 43) : Nat := 205-(size 2060 g+size 2060 (pred g))
def cap (g : Fin 43) : Nat := 75-size 2060 g

private theorem hc : ∀ g : Fin 43, size 2060 g + size 2060 (pred g)≤205 := by decide +kernel
private abbrev Bs (g : Fin 43) := actualPlan.cyclicBanks (c:=205) ha hn hc g
private theorem hp : ∀ g, size 2060 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 2060 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,8), (false,19)],[(true,5), (false,16)]), ([(true,8), (false,20)],[(true,5), (false,10), (true,1), (false,3), (true,1)]), ([(true,9), (false,9), (true,1), (false,8)],[(true,5), (false,15)]), ([(true,8), (false,19)],[(true,7), (false,12), (true,2)]), ([(true,8), (false,19)],[(true,6), (false,11), (true,1), (false,3)]), ([(true,8), (false,19)],[(true,5), (false,10), (true,1), (false,4), (true,1)]), ([(true,7), (false,20)],[(true,5), (false,6), (true,1), (false,9)]), ([(true,7), (false,20)],[(true,4), (false,3), (true,1), (false,13)]), ([(true,7), (false,20)],[(true,4), (false,16), (true,1)]), ([(true,6), (false,21)],[(true,4), (false,12), (true,1), (false,3), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,6), (true,1), (false,9)]), ([(true,8), (false,20)],[(true,6), (false,14)]), ([(true,9), (false,18)],[(true,6), (false,14)]), ([(true,9), (false,18)],[(true,6), (false,4), (true,1), (false,10)]), ([(true,8), (false,19)],[(true,6), (false,1), (true,1), (false,13)]), ([(true,8), (false,19)],[(true,6), (false,14), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,13), (true,1), (false,1), (true,1)]), ([(true,7), (false,20)],[(true,5), (false,9), (true,1), (false,6)]), ([(true,7), (false,20)],[(true,4), (false,7), (true,1), (false,8), (true,1)]), ([(true,6), (false,21)],[(true,4), (false,2), (true,1), (false,14)]), ([(true,6), (false,21)],[(true,4), (false,15), (true,1), (false,1)]), ([(true,8), (false,19)],[(true,5), (false,9), (true,1), (false,6)]), ([(true,8), (false,20)],[(true,5), (false,3), (true,1), (false,11)]), ([(true,9), (false,18)],[(true,5), (false,3), (true,1), (false,11)]), ([(true,9), (false,18)],[(true,6), (false,7), (true,1), (false,7)]), ([(true,8), (false,19)],[(true,6), (false,5), (true,1), (false,8), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,3), (true,1), (false,12)]), ([(true,7), (false,20)],[(true,6), (false,14), (true,1)]), ([(true,7), (false,20)],[(true,5), (false,12), (true,1), (false,3)]), ([(true,7), (false,20)],[(true,4), (false,10), (true,1), (false,5), (true,1)]), ([(true,6), (false,21)],[(true,4), (false,5), (true,1), (false,11)]), ([(true,6), (false,21)],[(true,3), (false,2), (true,1), (false,14), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,13), (true,1), (false,1), (true,1)]), ([(true,8), (false,20)],[(true,5), (false,7), (true,1), (false,6), (true,1)]), ([(true,9), (false,6), (true,1), (false,11)],[(true,5), (false,15)]), ([(true,9), (false,18)],[(true,6), (false,10), (true,1), (false,4)]), ([(true,8), (false,19)],[(true,6), (false,8), (true,1), (false,5), (true,1)]), ([(true,8), (false,19)],[(true,5), (false,6), (true,1), (false,9)]), ([(true,7), (false,20)],[(true,5), (false,3), (true,1), (false,11), (true,1)]), ([(true,7), (false,20)],[(true,5), (false,16)]), ([(true,7), (false,20)],[(true,4), (false,13), (true,1), (false,3)]), ([(true,6), (false,21)],[(true,4), (false,9), (true,1), (false,6), (true,1)]), ([(true,6), (false,21)],[(true,3), (false,5), (true,1), (false,11), (true,1)])]
def secondaryData : Array Bands := #[([(false,6), (true,15), (false,6)],[(false,3), (true,5), (false,1), (true,11), (false,1)]), ([(false,8), (true,13), (false,6)],[(false,5), (true,16)]), ([(false,8), (true,12), (false,8)],[(false,5), (true,10), (false,1), (true,3), (false,1)]), ([(false,9), (true,9), (false,1), (true,1), (false,7)],[(false,5), (true,15)]), ([(false,8), (true,13), (false,6)],[(false,7), (true,12), (false,2)]), ([(false,8), (true,13), (false,6)],[(false,6), (true,11), (false,1), (true,3)]), ([(false,8), (true,13), (false,6)],[(false,5), (true,10), (false,1), (true,4), (false,1)]), ([(false,7), (true,14), (false,6)],[(false,5), (true,6), (false,1), (true,9)]), ([(false,7), (true,14), (false,6)],[(false,4), (true,3), (false,1), (true,13)]), ([(false,7), (true,14), (false,6)],[(false,4), (true,16), (false,1)]), ([(false,6), (true,15), (false,6)],[(false,4), (true,12), (false,1), (true,3), (false,1)]), ([(false,8), (true,13), (false,6)],[(false,5), (true,6), (false,1), (true,9)]), ([(false,8), (true,12), (false,8)],[(false,6), (true,14)]), ([(false,9), (true,11), (false,7)],[(false,6), (true,14)]), ([(false,9), (true,12), (false,6)],[(false,6), (true,4), (false,1), (true,10)]), ([(false,8), (true,13), (false,6)],[(false,6), (true,1), (false,1), (true,13)]), ([(false,8), (true,13), (false,6)],[(false,6), (true,14), (false,1)]), ([(false,8), (true,13), (false,6)],[(false,5), (true,13), (false,1), (true,1), (false,1)]), ([(false,7), (true,14), (false,6)],[(false,5), (true,9), (false,1), (true,6)]), ([(false,7), (true,14), (false,6)],[(false,4), (true,7), (false,1), (true,8), (false,1)]), ([(false,6), (true,15), (false,6)],[(false,4), (true,2), (false,1), (true,14)]), ([(false,6), (true,15), (false,6)],[(false,4), (true,15), (false,1), (true,1)]), ([(false,8), (true,13), (false,6)],[(false,5), (true,9), (false,1), (true,6)]), ([(false,8), (true,12), (false,8)],[(false,5), (true,3), (false,1), (true,11)]), ([(false,9), (true,11), (false,7)],[(false,5), (true,3), (false,1), (true,11)]), ([(false,9), (true,12), (false,6)],[(false,6), (true,7), (false,1), (true,7)]), ([(false,8), (true,13), (false,6)],[(false,6), (true,5), (false,1), (true,8), (false,1)]), ([(false,8), (true,13), (false,6)],[(false,5), (true,3), (false,1), (true,12)]), ([(false,7), (true,14), (false,6)],[(false,6), (true,14), (false,1)]), ([(false,7), (true,14), (false,6)],[(false,5), (true,12), (false,1), (true,3)]), ([(false,7), (true,14), (false,6)],[(false,4), (true,10), (false,1), (true,5), (false,1)]), ([(false,6), (true,15), (false,6)],[(false,4), (true,5), (false,1), (true,11)]), ([(false,6), (true,15), (false,6)],[(false,3), (true,2), (false,1), (true,14), (false,1)]), ([(false,8), (true,13), (false,6)],[(false,5), (true,13), (false,1), (true,1), (false,1)]), ([(false,8), (true,12), (false,8)],[(false,5), (true,7), (false,1), (true,6), (false,1)]), ([(false,9), (true,6), (false,1), (true,4), (false,7)],[(false,5), (true,15)]), ([(false,9), (true,12), (false,6)],[(false,6), (true,10), (false,1), (true,4)]), ([(false,8), (true,13), (false,6)],[(false,6), (true,8), (false,1), (true,5), (false,1)]), ([(false,8), (true,13), (false,6)],[(false,5), (true,6), (false,1), (true,9)]), ([(false,7), (true,14), (false,6)],[(false,5), (true,3), (false,1), (true,11), (false,1)]), ([(false,7), (true,14), (false,6)],[(false,5), (true,16)]), ([(false,7), (true,14), (false,6)],[(false,4), (true,13), (false,1), (true,3)]), ([(false,6), (true,15), (false,6)],[(false,4), (true,9), (false,1), (true,6), (false,1)])]
def data (s : Bool) (g : Fin 43) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 43) : Prop :=
  let i := source s g
  let k := size 2060 i-literalTail i
  let B := data s g
  expandBits B.1=bandFlags (flagsSeenBy (actualPlan.paint i) 0 g.val) (literalDiff i) k ∧
  expandBits B.2=bandFlags (flagsSeenBy (actualPlan.paint i) k g.val) (literalDiff i) (literalTail i) ∧
  admissibleBlocks (literalDiff i) 0 B.1 ∧ admissibleBlocks (literalDiff i) 0 B.2

instance (s : Bool) (g : Fin 43) : Decidable (Valid s g) := by
  unfold Valid
  infer_instance

private theorem validU : ∀ g : Fin 43, Valid false g := by decide +kernel
private theorem validV : ∀ g : Fin 43, Valid true g := by decide +kernel

private def donorBands (s : Bool) (g : Fin 43) (h : Valid s g) :
    Plan.DonorBands actualPlan (source s g) g :=
  ⟨(data s g).1,(data s g).2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def dataRuns (s : Bool) (g : Fin 43) : List (Nat × Nat) :=
  let d := literalDiff (source s g)
  ticketRuns d false 0 0 (data s g).1 ++ ticketRuns d false 0 0 (data s g).2

private theorem capAll : ∀ g : Fin 43,
    actualRunCap (size 2060 (source false g)) (size 2060 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 43,
    slots g*cap g-(2060-size 2060 g-size 2060 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 43) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_43_75_205_band : GridSpan 43 75 205 (expected 43 75 205) := by
  have hr : expected 43 75 205 = 2060 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 2060 (source false g)) (size 2060 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(2060-size 2060 g-size 2060 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_43_75_205_band
end
end RectangularH3.Centered.FloorRoster.NewBand43_75_205
