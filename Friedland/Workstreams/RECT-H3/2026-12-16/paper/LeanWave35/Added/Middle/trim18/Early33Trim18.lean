import EarlyFive18_20_26W31Grid
import Early30Core
import MatchingCovers

namespace RectangularH3.Middle29.Early

/-- Definitional equality identifies Roster32 (outstanding.drop 2)
with Remaining31, without importing the early and upper atlases here. -/
def Roster32 (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ a b c, (a,b,c) ∈ l → GridSpan a b c (expected a b c)

def remove32 (l : List (ℕ × ℕ × ℕ)) (a b c : ℕ) :=
  l.filter (fun x => decide (x ≠ (a,b,c)))

theorem trim32 {a b c : ℕ} (l : List (ℕ × ℕ × ℕ))
    (w : GridSpan a b c (expected a b c)) : Roster32 l ↔ Roster32 (remove32 l a b c) := by
  constructor
  · intro h i j k hi
    exact h i j k (List.mem_filter.mp hi).1
  · intro h i j k hi
    by_cases he : (i,j,k) = (a,b,c)
    · simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      exact w
    exact h i j k (List.mem_filter.mpr ⟨hi,decide_eq_true he⟩)

#print axioms trim32
end RectangularH3.Middle29.Early

/-! Only import the header of the 59-key index, and the single new
certificate, to avoid reloading the heavy atlas and all interior cases. -/
namespace RectangularH3.Middle29.Early

def after18 := remove32 (outstanding.drop 2) 18 20 26

theorem after18_count : after18.length = 56 := by decide +kernel

theorem after18_iff : Roster32 (outstanding.drop 2) ↔ Roster32 after18 :=
  trim32 (a:=18) (b:=20) (c:=26) _ OrbitFixed28.Five.verified_early_18_20_26

#print axioms after18_count
#print axioms after18_iff
end RectangularH3.Middle29.Early
