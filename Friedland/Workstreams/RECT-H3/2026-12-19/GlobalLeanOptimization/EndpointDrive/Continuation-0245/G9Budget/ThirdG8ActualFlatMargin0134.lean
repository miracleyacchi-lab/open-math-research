import ThirdG8RankDP0027
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RectangularH3.ThirdG9

/-- Closed edge count produced by the original chronological donor
selections: one ordinary radial, and two directions per selected star. -/
def g8OriginalEdgeCount0134 : List Bool → ℕ
  | [] => 0
  | b::tail => g8OriginalEdgeCount0134 tail + 1 + if b then 2*tail.length else 0

/-- High effective rank needs no finite DP table at all. When a block
of m actual labels has rank at least 2m−1, its entire ordinary edge
count is a valid lower bound. This works for the actual partial-star
selection, not just a complete donor. -/
theorem g8_actual_flat_margin0134 (s : List Bool) (r : ℕ)
    (h : 2*s.length ≤ r+1) : g8OriginalEdgeCount0134 s ≤ g8RankDP0027 s r := by
  induction s generalizing r with
  | nil => rfl
  | cons x xs ih =>
    have hh : 2*xs.length+1 ≤ r := by simp only [List.length_cons] at h; omega
    have h₀ : g8OriginalEdgeCount0134 xs ≤ g8RankDP0027 xs r := ih r (by omega)
    cases x with
    | false =>
      simp [g8OriginalEdgeCount0134,g8RankDP0027,show r ≠ 0 by omega]
      exact h₀
    | true =>
      cases r with
      | zero => omega
      | succ r =>
        cases r with
        | zero =>
          have hXs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst xs
          decide
        | succ r =>
          have h₁ := ih (r+1) (by omega : 2*xs.length ≤ r+1+1)
          have h₂ := ih r (by omega : 2*xs.length ≤ r+1)
          simp only [g8OriginalEdgeCount0134,g8RankDP0027,if_true]
          have h₃ := ih (r+2) (by omega : 2*xs.length ≤ r+2+1)
          simp only [List.length_cons] at *
          exact le_min (by omega) (le_min (by omega) (by omega))

#print axioms g8_actual_flat_margin0134
end RectangularH3.ThirdG9

namespace RectangularH3.ThirdG9
open scoped BigOperators

/-- Feed the strict occupied-ordinary-chart margin, without a table, on
the full-edge-budget high-rank subdomain. The aggregate edge supply is
the cardinality of the actual ordinary graph; shared bridge edges are
not included here. -/
theorem g8_full_edge_flat_strict0134 {C : Type*} [Fintype C]
    (S : C → List Bool) (a b r : ℕ)
    (hr : 0<r) (ha : r ≤ a) (hb : r ≤ b)
    (hflat : ∀ c, 2*(S c).length ≤ r+1)
    (hEdge : a*b ≤ ∑ c, g8OriginalEdgeCount0134 (S c)) :
    r*(a+b-r)-1 < ∑ c, g8RankDP0027 (S c) r := by
  classical
  have hb' : a+b-r = a+(b-r) := by omega
  have hDim : r*(a+b-r) ≤ a*b := calc
    r*(a+b-r) = r*a+r*(b-r) := by rw [hb',Nat.mul_add]
    _ ≤ r*a+a*(b-r) := Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _
    _ = a*b := by rw [Nat.mul_comm r a,← Nat.mul_add,Nat.add_sub_of_le hb]
  have hPos : 0 < r*(a+b-r) := Nat.mul_pos hr (by omega)
  have hh := hDim.trans (hEdge.trans (Finset.sum_le_sum fun c _ =>
    g8_actual_flat_margin0134 (S c) r (hflat c)))
  omega

#print axioms g8_full_edge_flat_strict0134
end RectangularH3.ThirdG9
