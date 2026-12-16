import OddSlack
import OddTarget

/-! For the odd second-normal layer at a>=5 only the paired two-relation
block needs a further geometric witness. The ordinary single-row witness
is already furnished by actual appended-row normal spaces. -/
namespace RectangularH3.Gale
open Nodal

variable {a b c m : ℕ}

theorem odd_grid_of_pair (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b+2) (hodd : a+b=2*m+1)
    (hPair : ∀ e : Paired m ↪ Fin (expected a b c),
      ∃ x : Fin (expected a b c) → Fin a → ℂ,
        ∃ y : Fin (expected a b c) → Fin b → ℂ, GaleDirect e (pairCharge m) x y) :
    GridSpan a b c (expected a b c) := by
  by_cases hm : 6 ≤ m
  · apply odd_grid_of_local h hE hodd hPair
    intro e
    have hcard : Fintype.card (Single m) ≤ m := by
      change Fintype.card (Fin 1 ⊕ Fin (m-1)) ≤ _
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      omega
    obtain ⟨x,y,hD⟩ := Four.odd_direct_large h ha hE hodd hm hcard e
    refine ⟨x,y,?_⟩
    intro F hF hs
    apply hD F hF
    intro j i
    have hh := hs 0 j i
    have he (p : Single m) : singleCharge m 0 p = 1 := by
      rcases p with p|p
      · simp [singleCharge, Subsingleton.elim p (0 : Fin 1)]
      · rfl
    simpa only [he,one_mul] using hh
  · exact grid_through_six a b c h (by omega)

#print axioms odd_grid_of_pair
end RectangularH3.Gale
