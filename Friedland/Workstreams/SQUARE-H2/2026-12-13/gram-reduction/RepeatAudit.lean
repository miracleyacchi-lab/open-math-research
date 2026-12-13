import Repeat
open ResearchVerification.Friedland.SquareH2.DiagonalStack.Gram
#print axioms periodic
#print axioms aggregate_eq
#print axioms compact_iff
#print axioms compact_tests_iff
#print axioms exact_of_compact
#check exact_of_compact
#print CompactTests
#print Compact
#print axioms inverse_product
#print axioms raw_eq
#print axioms products_iff
#print axioms exact_of_products
#check exact_of_products
#print Products

namespace ResearchVerification.Friedland.SquareH2.Trim
open SquareWidthAnchors

def Uses (a m : ℕ) (i : Fin 90) : Prop :=
  (pair i).1=a ∧ (pair i).2 ≤ m ∧ (pair i).2%2=m%2 ∧
  expected a m=expected a (pair i).2+a*((m-(pair i).2)/2)

theorem for_width (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (h : ∀ i : Fin 90, Uses a m i → BoundedSquare a (pair i).2) : BoundedSquare a m := by
  apply Smaller.supported a m ha hm
  intro j h₀ h₁ h₂ h₃
  have hh : BoundedSquare (Smaller.atPending j).1 (Smaller.atPending j).2 := by
    rcases Further.locate j with he|he
    · rw [he];exact Further.big2197
    obtain ⟨k,hk⟩ := he
    rcases locate k with e|e|e|e
    · rw [← hk,e];exact rank2352
    · rw [← hk,e];exact rank2475
    · rw [← hk,e];exact rank2548
    obtain ⟨i,hi⟩ := e
    have hw : Uses a m i := by
      rw [Uses,hi,hk]
      exact ⟨h₀,h₁,h₂,h₃⟩
    have hg := h i hw
    rw [hi,hk] at hg
    rw [h₀];exact hg
  rwa [h₀] at hh

def start (a : ℕ) : ℕ :=
  match a with
  | 8 => 33
  | 9 => 18
  | 10 => 16
  | 11 => 16
  | 12 => 17
  | 13 => 15
  | _ => a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start_ok : ∀ j : Fin 90, start (pair j).1 ≤ (pair j).2 := by decide +kernel

theorem interval (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m) (hu : m < start a) :
    BoundedSquare a m := by
  apply for_width a m ha hm
  intro j hj
  have hs := start_ok j
  rw [hj.1] at hs
  exact (Nat.not_lt_of_ge (hs.trans hj.2.1) hu).elim

end ResearchVerification.Friedland.SquareH2.Trim

open ResearchVerification.Friedland.SquareH2
#print axioms Trim.for_width
#print axioms Trim.interval
#check Trim.interval
