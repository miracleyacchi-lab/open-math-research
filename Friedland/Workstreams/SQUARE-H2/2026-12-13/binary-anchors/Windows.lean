import Smaller
namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors ClosedAxes

def bound (a : ℕ) : ℕ :=
  match a with
  | 8 => 33
  | 9 => 18
  | 10 => 16
  | 11 => 15
  | 12 => 14
  | _ => a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start_bound : ∀ j : Fin 94,
    bound (atPending j).1 ≤ (atPending j).2 := by decide +kernel

theorem supported (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (h : ∀ j : Fin 94, (atPending j).1=a → (atPending j).2 ≤ m →
        (atPending j).2%2=m%2 →
        expected a m=expected a (atPending j).2+a*((m-(atPending j).2)/2) →
        BoundedSquare a (atPending j).2) :
    BoundedSquare a m := by
  apply by_width a ha m hm
  intro i hi
  obtain ⟨e,h₁,h₂,h₃⟩ := hi
  have hl : BoundedSquare (item i).1 (item i).2 := by
    rcases locate i with e'|e'|e'|e'|e'|e'|e'|e'|e'|e'|e'|e'|e'|e'
    · rw [e'];exact witness1728
    · rw [e'];exact witness1800
    · rw [e'];exact witness1000
    · rw [e'];exact witness2048
    · rw [e'];exact witness648
    · rw [e'];exact witness800
    · rw [e'];exact witness900
    · rw [e'];exact witness1296
    · rw [e'];exact witness1331
    · rw [e'];exact witness729
    · rw [e'];exact witness1089
    · rw [e'];exact witness2025
    · rw [e'];exact witness1584
    · obtain ⟨j,he⟩ := e'
      have g := h j
      rw [he] at g
      rw [e]
      exact g e h₁ h₂ h₃
  rwa [e] at hl

theorem window (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m) (h : m < bound a) :
    BoundedSquare a m := by
  apply supported a m ha hm
  intro j e le
  have h' := start_bound j
  rw [e] at h'
  exact ((Nat.not_lt_of_ge (h'.trans le)) h).elim

theorem eight (m : ℕ) (hl : 8 ≤ m) (hu : m ≤ 32) : BoundedSquare 8 m :=
  window 8 m le_rfl hl (show m<33 by omega)
end ResearchVerification.Friedland.SquareH2.Smaller
