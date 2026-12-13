import Diag2560
import RowProducts
import Solver1009
import RepeatAudit

namespace ResearchVerification.Friedland.SquareH2.Fixed89
open SquareWidthAnchors DiagonalStack DiagonalStack.Gram DiagonalStack.Frozen
open _root_.Friedland.Binary _root_.Friedland.Word.Multiplication
open LiteralParameterGlue

theorem rank2560 : BoundedSquare 10 16 :=
  LiftTwo.of_trim 10 16 Diag2560.P 54 Diag2560.tail 2267 Diag2560.ops
    (by decide) (by decide) Diag2560.check

def pick (j : Fin 89) : Fin 90 := ⟨if j.val<39 then j.val else j.val+1, by split <;> omega⟩
def pair (j : Fin 89) := Trim.pair (pick j)

theorem special : Trim.pair 39=(10,16) := by decide +kernel

theorem locate (i : Fin 90) : i=39 ∨ ∃ j, pick j=i := by
  by_cases he : i.val=39
  · exact .inl (Fin.ext he)
  right
  by_cases hl : i.val<39
  · refine ⟨⟨i.val,by omega⟩,Fin.ext ?_⟩
    exact if_pos hl
  · refine ⟨⟨i.val-1,by omega⟩,Fin.ext ?_⟩
    simp only [pick]
    split <;> omega

def Left : Prop := ∀ j, BoundedSquare (pair j).1 (pair j).2

theorem iff_left : H2AnchorEquivalence.H2Exact ↔ Left := by
  rw [Trim.iff_left]
  refine ⟨fun h j => h (pick j),?_⟩
  intro h i
  rcases locate i with rfl|⟨j,rfl⟩
  · rw [special];exact rank2560
  · exact h j

theorem for_width (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (h : ∀ j, Trim.Uses a m (pick j) → BoundedSquare a (pair j).2) :
    BoundedSquare a m := by
  apply Trim.for_width a m ha hm
  intro i hi
  rcases locate i with rfl|⟨j,rfl⟩
  · rw [Trim.Uses,special] at hi
    rw [special,← hi.1]
    exact rank2560
  · exact h j hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem size : ∀ j : Fin 89, 2744 ≤ (pair j).1*((pair j).2*(pair j).2) := by
  decide +kernel

noncomputable section
local instance pr89 : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

def priv (c : Profile) (hq : c.copies ≤ c.q) : Factors c :=
  fun i => Solver.solve (normal (border (block c hq i)))

def run (c : Profile) : Bool :=
  if hc : 1≤c.copies then
    if hq : c.copies≤c.q then
      decide (∀ i, Solver.confirm (normal (border (block c hq i)))=true) &&
        Solver.confirm (rawTotal c hc hq (priv c hq))
    else false
  else false

theorem tests_of_run (c : Profile) (h : run c=true) : RowTests c := by
  unfold run at h
  split at h
  next hc =>
    split at h
    next hq =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨hc,hq,priv c hq,Solver.solve (rawTotal c hc hq (priv c hq)),
        of_decide_eq_true h₁,h₂⟩
    next => contradiction
  next => contradiction

def check (j : Fin 89) := run (atIndex (seed (pick j)))
def all : Bool := decide (∀ j, check j=true)

theorem result (j : Fin 89) (h : check j=true) :
    BoundedSquare (pair j).1 (pair j).2 := by
  unfold pair
  rw [← seed_pair]
  refine at_index _ ((compact_iff _ ?_ ?_).mp
    ((products_iff _).mp (of_rows _ (tests_of_run _ h))))
  all_goals
    have he := aligned (seed (pick j))
    simp only [agrees,decide_eq_true_eq] at he
    first | exact he.2.2.2.2.2.1 | exact he.2.2.2.2.2.2

theorem exact_of_all (h : all=true) : H2AnchorEquivalence.H2Exact :=
  iff_left.mpr fun j => result j (of_decide_eq_true h j)

end
end ResearchVerification.Friedland.SquareH2.Fixed89
