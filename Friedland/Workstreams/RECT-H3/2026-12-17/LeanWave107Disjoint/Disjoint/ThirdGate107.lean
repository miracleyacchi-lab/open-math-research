import ThirdDisjoint107
import Reuse107

namespace RectangularH3.EarlyTransport46

private theorem band_order107 {a b s t : Nat} (hab : a ≤ b) (ht : t < a)
    (hst : s < t) : (s+1)*(a+b-2-s) ≤ t*(a+b-2-t+1) := by
  let v := a+b-2-s-t
  have h₁ : a+b-2-s = t+v := by dsimp [v]; omega
  have h₂ : a+b-2-t+1 = s+1+v := by dsimp [v]; omega
  rw [h₁,h₂,Nat.mul_add,Nat.mul_add t,Nat.mul_comm (s+1) t]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right v hst) _

/-- The canonical index cannot be chosen differently in two calls. -/
theorem third_base_unique107 {a b s t : Nat} (x : ThirdBase107 a b s)
    (y : ThirdBase107 a b t) : s=t := by
  obtain ⟨_,hab,_,_,_,hs,hlo,hhi⟩ := x
  obtain ⟨_,_,_,_,_,ht,hlo',hhi'⟩ := y
  rcases Nat.lt_trichotomy s t with hst|hst|hst
  · exact (Nat.not_lt_of_ge ((band_order107 hab ht hst).trans hlo') hhi).elim
  · exact hst
  · exact (Nat.not_lt_of_ge ((band_order107 hab hs hst).trans hlo) hhi').elim

theorem third_branches_disjoint107 {a b s t : Nat}
    (h : ThirdThin107 a b s) (k : ThirdNegative107 a b t) : False := by
  have he := third_base_unique107 h.1 k.1
  subst t
  exact Nat.not_lt_of_ge h.2.2.1 k.2.1

/-- Both budget signs can immediately exploit the analytic width theorem. -/
def ThirdLeft107 (Hit : Nat → Nat → Prop) (a b : Nat) : Prop :=
  ¬ (25 ≤ a ∧ 6*a ≤ b ∧ 696 ≤ b) ∧ ¬Hit a b ∧
    ((∃ s, ThirdThin107 a b s) ∨ (∃ s, ThirdNegative107 a b s))

theorem third_grid_of_left107 {a b : Nat} (ha : 4 ≤ a) (hab : a ≤ b)
    {Hit : Nat → Nat → Prop}
    (known : ∀ {i j : Nat}, Hit i j →
      GridSpan i j (i+j+1) (expected i j (i+j+1)))
    (rest : ThirdLeft107 Hit a b →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases done : Hit a b
  · exact known done
  by_cases wide : 25 ≤ a ∧ 6*a ≤ b ∧ 696 ≤ b
  · rcases wide with ⟨ha',hw,hb⟩
    by_cases hf : expected a b (a+b+1) = (a*(2*b+3)) ⌈/⌉ 4
    · exact third_gap_direct_four_unified103 (by omega) (by omega) hf
    exact third_gap_analytic_pure_grid100 ha' hw hb hf
  exact third_gap_disjoint107 ha hab
    (fun s h => rest ⟨wide,done,Or.inl ⟨s,h⟩⟩)
    (fun s h => rest ⟨wide,done,Or.inr ⟨s,h⟩⟩)

#print axioms third_base_unique107
#print axioms third_branches_disjoint107
#print axioms third_grid_of_left107
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46
def thirdResolved (Hit : Nat → Nat → Prop) : Scope :=
  fun a b c => c=a+b+1 ∧ ¬ ThirdLeft107 Hit a b

theorem thirdResolved_valid {Hit : Nat → Nat → Prop}
    (known : ∀ {i j : Nat}, Hit i j → Goal i j (i+j+1)) :
    Valid (thirdResolved Hit) := by
  rintro a b c hs ⟨rfl,h⟩
  exact third_grid_of_left107 hs.first hs.ordered₁ known (fun u => (h u).elim)

/-- Feed an arbitrary actual GridSpan interval union into either official
scope. The old geometry and the two sign callbacks are never charged twice. -/
theorem all_after_third {P K : Scope} {Hit : Nat → Nat → Prop}
    (m : Middle) (w : Archive K)
    (known : ∀ {i j : Nat}, Hit i j → Goal i j (i+j+1)) :
    All P ↔ OpenCells (afterHit P (fun a b c =>
      thirdResolved Hit a b c ∨ historical K a b c)) :=
  (afterHit_iff (P:=P) (union_valid (thirdResolved_valid known)
    (historical_valid w))).trans ⟨cells_of_all, all_of_cells m⟩

#print axioms thirdResolved_valid
#print axioms all_after_third
end RectangularH3.Backwards107
