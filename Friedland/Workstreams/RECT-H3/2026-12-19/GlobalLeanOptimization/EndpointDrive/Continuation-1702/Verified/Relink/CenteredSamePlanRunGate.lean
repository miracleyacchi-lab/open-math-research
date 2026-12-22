import CenteredRunExactCapacity
import CenteredCyclicNumeric

open scoped BigOperators
namespace RectangularH3.Centered.Histogram

/-- The compressed labels must be the labels of the same actual weight
function, in the same order. No independent choice of a second mask. -/
structure ActualRunReceipt {n : ℕ} (w : Fin n → ℕ) where
  data : List (ℕ × ℕ)
  actual : List.ofFn w = expandRuns data

private theorem countP_one {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x = true <;> simp [h,ih, Nat.add_comm]

theorem paddedCount_from_actual_runs {n e t : ℕ} {w : Fin n → ℕ}
    (R : ActualRunReceipt w) :
    paddedCount e w t = paddedRuns e t R.data := by
  by_cases ht : t=0
  · simp [ht,paddedCount,paddedRuns]
  unfold paddedCount paddedRuns
  rw [if_neg ht,if_neg ht,←count_expandRuns,←R.actual,above,Finset.card_filter,
    countP_one,List.map_ofFn,List.sum_ofFn]
  simp

theorem moment_from_actual_runs {n : ℕ} {w : Fin n → ℕ}
    (R : ActualRunReceipt w) :
    (∑ i, (w i-1))=runMoment R.data := by
  rw [←expanded_moment,←R.actual,List.map_ofFn,List.sum_ofFn]
  rfl

theorem max_from_actual_runs {n : ℕ} {w : Fin n → ℕ} (R : ActualRunReceipt w)
    (i : Fin n) : w i≤runMax R.data := by
  apply expanded_le_max
  rw [←R.actual]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

def actualRunCap (m n e K : ℕ) (p q : List (ℕ × ℕ)) : Bool :=
  capacityByBounds m n e K (runMax p) (runMax q) (runMoment p) (runMoment q) ||
  runSupportCheck p q K e

theorem caps_from_actual_runs {m n e K : ℕ} {w : Fin m → ℕ} {z : Fin n → ℕ}
    (P : ActualRunReceipt w) (Q : ActualRunReceipt z)
    (ok : actualRunCap m n e K P.data Q.data=true) :
    ∀ t≤K+1, paddedCount e w t+paddedCount e z (K+1-t)≤e := by
  rw [actualRunCap,Bool.or_eq_true] at ok
  rcases ok with hb | hg
  · exact paddedCount_of_capacityByBounds w z (max_from_actual_runs P) (max_from_actual_runs Q)
      (moment_from_actual_runs P).le (moment_from_actual_runs Q).le hb
  · intro t ht
    rw [paddedCount_from_actual_runs P,paddedCount_from_actual_runs Q]
    exact paddedRuns_of_check _ _ _ _ hg t ht

#print axioms caps_from_actual_runs
end RectangularH3.Centered.Histogram

namespace RectangularH3.Centered.FloorRoster.Plan
open Packet Histogram
noncomputable section
variable {a b c r : ℕ}

/-- Compressed moments and support counts share one physical Plan. The
equalities in the two receipt families are about its own painted labels,
not histograms of an independently chosen packet. -/
theorem grid_of_same_plan_runs (D : Plan a b r) (ha : 4≤a) (hn : D.next=succ)
    (hc : ∀ g : Fin a, size r g + size r (reverse g ⟨0,by omega⟩)≤c)
    (hp : ∀ g, size r (reverse g ⟨1,by omega⟩)≤(D.cyclicBanks ha hn hc g).e)
    (hs : ∀ g, size r (reverse g ⟨2,by omega⟩)≤(D.cyclicBanks ha hn hc g).e) :
    let B := fun g => D.cyclicBanks ha hn hc g
    let w := fun g => (D.cyclicPairs ha hn hc hp hs g).primaryWeight
      (D.paint (reverse g ⟨1,by omega⟩))
    let z := fun g => (D.cyclicPairs ha hn hc hp hs g).secondaryWeight
      (D.paint (reverse g ⟨2,by omega⟩))
    ∀ (P : ∀ g, ActualRunReceipt (w g)) (Q : ∀ g, ActualRunReceipt (z g)),
      (∀ g, actualRunCap (size r (reverse g ⟨1,by omega⟩))
        (size r (reverse g ⟨2,by omega⟩)) (B g).e (B g).k (P g).data (Q g).data=true) →
      (∀ g, (B g).e*(B g).k-(r-size r g-size r (reverse g ⟨0,by omega⟩))≤
        runMoment (P g).data+runMoment (Q g).data) →
      GridSpan a b c r := by
  dsimp only
  intro P Q hCap hBudget
  apply D.grid_of_numerical_masks ha hn hc hp hs
  · intro g
    exact caps_from_actual_runs (P g) (Q g) (hCap g)
  · intro g
    rw [moment_from_actual_runs (P g),moment_from_actual_runs (Q g)]
    exact hBudget g

#print axioms grid_of_same_plan_runs
end
end RectangularH3.Centered.FloorRoster.Plan
