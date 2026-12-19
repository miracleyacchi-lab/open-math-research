import CenteredLiteralPlanBands

namespace RectangularH3.Centered
open Histogram
noncomputable section

@[simp] theorem actual_paint_run_receipt_at_size_data (paint : ℕ → ℕ) (n k d q g : ℕ)
    (hn : n=k+q) (hd : d≤k)
    (x y : List (Bool × ℕ))
    (hx : expandBits x=bandFlags (flagsSeenBy paint 0 g) d k)
    (hy : expandBits y=bandFlags (flagsSeenBy paint k g) d q)
    (hxx : admissibleBlocks d 0 x) (hyy : admissibleBlocks d 0 y) :
    (actual_paint_run_receipt_at_size paint n k d q g hn hd x y hx hy hxx hyy).data =
      ticketRuns d false 0 0 x ++ ticketRuns d false 0 0 y := by
  subst n
  rfl

namespace FloorRoster.Plan
theorem DonorBands.receipt_data {a b r : ℕ} {D : Plan a b r} {i g : Fin a}
    (B : DonorBands D i g) :
    B.receipt.data = ticketRuns (D.diff i) false 0 0 B.x ++
      ticketRuns (D.diff i) false 0 0 B.y := by
  unfold DonorBands.receipt
  apply actual_paint_run_receipt_at_size_data
end FloorRoster.Plan

def admissibleDec (d : Nat) : (j : Nat) → (xs : List (Bool × Nat)) →
    Decidable (admissibleBlocks d j xs)
  | _, [] => isTrue trivial
  | j, (b,n)::xs =>
    letI := admissibleDec d (j+n) xs
    inferInstanceAs (Decidable ((b=true → j+n≤d) ∧ admissibleBlocks d (j+n) xs))

instance (d j : Nat) (xs : List (Bool × Nat)) : Decidable (admissibleBlocks d j xs) :=
  admissibleDec d j xs

#print axioms FloorRoster.Plan.DonorBands.receipt_data
end
end RectangularH3.Centered

namespace RectangularH3.Centered.FloorRoster.NewBandPilot
noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def literalTail (i : Fin 25) : Nat := (#[17, 17, 17, 18, 17, 17, 18, 17, 17, 18, 17, 17, 17, 17, 18, 17, 17, 18, 17, 17, 18, 17, 17, 18, 17] : Array Nat)[i.val]!
def literalMask (i : Fin 25) : Nat := (#[4397509640197, 35183298347020, 4397509640244, 4397509640216, 4396972769306, 8795556151309, 8795556151301, 17591112302614, 4397509640284, 140736951484419, 2197949513751, 2198486384645, 17591112302616, 70368207306755, 140736951484418, 70367670435845, 4397509640206, 4397509640197, 8795019280410, 17591649173511, 17591649173507, 35183298347021, 2198486384655, 8795556151348, 4396972769307] : Array Nat)[i.val]!
def literalDiff (i : Fin 25) : Nat := size 1166 i + size 1166 (succ i) - 76

def actualPlan : Plan 25 76 1166 where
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
def slots (g : Fin 25) : Nat := 157-(size 1166 g+size 1166 (pred g))
def cap (g : Fin 25) : Nat := 76-size 1166 g

private theorem hc : ∀ g : Fin 25, size 1166 g + size 1166 (pred g)≤157 := by decide +kernel
private abbrev Bs (g : Fin 25) := actualPlan.cyclicBanks (c:=157) ha hn hc g
private theorem hp : ∀ g, size 1166 (source false g)≤slots g := by decide +kernel
private theorem hs : ∀ g, size 1166 (source true g)≤slots g := by decide +kernel

abbrev Bands := List (Bool × Nat) × List (Bool × Nat)
def primaryData : Array Bands := #[([(true,2), (false,1), (true,1), (false,2), (true,12), (false,11)],[(false,14), (true,4)]), ([(false,2), (true,1), (false,2), (true,12), (false,13)],[(false,12), (true,5)]), ([(false,1), (true,1), (false,1), (true,14), (false,12)],[(false,13), (true,4)]), ([(true,2), (false,2), (true,13), (false,13)],[(false,15), (true,2)]), ([(true,2), (false,1), (true,1), (false,2), (true,11), (false,12)],[(false,13), (true,4)]), ([(true,3), (false,2), (true,13), (false,11)],[(false,13), (true,5)]), ([(true,1), (false,1), (true,1), (false,2), (true,12), (false,13)],[(false,12), (true,5)]), ([(false,1), (true,1), (false,2), (true,13), (false,12)],[(false,14), (true,3)]), ([(false,1), (true,1), (false,1), (true,15), (false,11)],[(false,14), (true,4)]), ([(true,1), (false,2), (true,1), (false,1), (true,12), (false,13)],[(false,14), (true,3)]), ([(true,2), (false,3), (true,1), (false,1), (true,10), (false,12)],[(false,13), (true,4)]), ([(false,2), (true,16), (false,11)],[(false,18)]), ([(false,3), (true,1), (false,1), (true,12), (false,13)],[(false,11), (true,6)]), ([(false,1), (true,1), (false,1), (true,14), (false,12)],[(false,12), (true,5)]), ([(true,3), (false,2), (true,12), (false,13)],[(false,14), (true,3)]), ([(false,2), (true,15), (false,12)],[(false,17)]), ([(true,1), (false,1), (true,16), (false,11)],[(false,18)]), ([(false,1), (true,1), (false,1), (true,14), (false,13)],[(false,16), (true,1)]), ([(true,1), (false,3), (true,13), (false,12)],[(false,13), (true,4)]), ([(false,1), (true,1), (false,1), (true,15), (false,11)],[(false,13), (true,5)]), ([(true,1), (false,1), (true,1), (false,2), (true,12), (false,13)],[(false,13), (true,4)]), ([(false,3), (true,14), (false,12)],[(false,15), (true,2)]), ([(false,2), (true,16), (false,11)],[(false,15), (true,3)]), ([(false,1), (true,1), (false,2), (true,13), (false,13)],[(false,15), (true,2)]), ([(false,4), (true,13), (false,12)],[(false,12), (true,5)])]
def secondaryData : Array Bands := #[([(true,4), (false,25)],[(true,12), (false,5)]), ([(false,2), (true,1), (false,1), (true,2), (false,23)],[(true,14), (false,4)]), ([(true,2), (false,1), (true,2), (false,25)],[(true,12), (false,5)]), ([(true,1), (false,1), (true,1), (false,26)],[(true,13), (false,4)]), ([(false,2), (true,2), (false,26)],[(true,15), (false,2)]), ([(false,2), (true,1), (false,1), (true,2), (false,23)],[(true,13), (false,4)]), ([(false,3), (true,2), (false,24)],[(true,13), (false,5)]), ([(false,1), (true,1), (false,1), (true,2), (false,25)],[(true,12), (false,5)]), ([(true,1), (false,1), (true,2), (false,25)],[(true,14), (false,3)]), ([(true,1), (false,1), (true,1), (false,26)],[(true,14), (false,4)]), ([(false,1), (true,2), (false,1), (true,1), (false,25)],[(true,14), (false,3)]), ([(false,2), (true,3), (false,1), (true,1), (false,22)],[(true,13), (false,4)]), ([(true,2), (false,27)],[(true,18)]), ([(true,3), (false,1), (true,1), (false,25)],[(true,11), (false,6)]), ([(true,1), (false,1), (true,1), (false,26)],[(true,12), (false,5)]), ([(false,3), (true,2), (false,25)],[(true,14), (false,3)]), ([(true,2), (false,27)],[(true,17)]), ([(false,1), (true,1), (false,27)],[(true,18)]), ([(true,1), (false,1), (true,1), (false,27)],[(true,16), (false,1)]), ([(false,1), (true,3), (false,25)],[(true,13), (false,4)]), ([(true,1), (false,1), (true,1), (false,26)],[(true,13), (false,5)]), ([(false,1), (true,1), (false,1), (true,2), (false,25)],[(true,13), (false,4)]), ([(true,3), (false,26)],[(true,15), (false,2)]), ([(true,2), (false,27)],[(true,15), (false,3)]), ([(true,1), (false,1), (true,2), (false,26)],[(true,15), (false,2)])]
def data (s : Bool) (g : Fin 25) : Bands :=
  (if s then secondaryData else primaryData)[g.val]!

def Valid (s : Bool) (g : Fin 25) : Prop :=
  let i := source s g
  let k := size 1166 i-literalTail i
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
    actualRunCap (size 1166 (source false g)) (size 1166 (source true g))
      (slots g) (cap g) (dataRuns false g) (dataRuns true g) = true := by decide +kernel

private theorem massAll : ∀ g : Fin 25,
    slots g*cap g-(1166-size 1166 g-size 1166 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 25) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_25_76_157_band : GridSpan 25 76 157 (expected 25 76 157) := by
  have hr : expected 25 76 157 = 1166 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands ha hn hc hp hs
    (fun g => donorBands false g (validU g)) (fun g => donorBands true g (validV g)) ?_ ?_
  · intro g
    change actualRunCap (size 1166 (source false g)) (size 1166 (source true g))
      (slots g) (cap g) (donorBands false g (validU g)).receipt.data
      (donorBands true g (validV g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using capAll g
  · intro g
    change slots g*cap g-(1166-size 1166 g-size 1166 (pred g)) ≤
      runMoment (donorBands false g (validU g)).receipt.data +
      runMoment (donorBands true g (validV g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, donorBands, dataRuns, planDiff] using massAll g

#print axioms exactGrid_25_76_157_band
end
end RectangularH3.Centered.FloorRoster.NewBandPilot
