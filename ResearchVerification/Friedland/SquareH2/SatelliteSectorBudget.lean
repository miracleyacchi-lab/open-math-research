import ResearchVerification.Friedland.UniformSatelliteBudget

/-! Exact ordered-sector budget for the existing uniform overmark
construction. k ordinary singleton triples, l complete satellite
triples, j residual satellites, s unmarked column triples, e residual
columns. All counts are signed until the geometric nonnegativity
conditions are established. The compatibility condition is essential:
a width-six/eight-mark anchor is only used without ordinary triples. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorBudget

def earlier (h t k l j s e : ℤ) : ℤ :=
  6*k + 9*k*(k-1) + 6*h*k + 6*k*(3*l+j) +
  3*l*(2*(3*h-2*t)-3) +
  3*s*(3*h-t+6*k+3*(3*l+j)) + e*(6*k+9*l)

def joint (h t j e : ℤ) : ℤ :=
  3*h^2-t*(2*h+1)+j*(2*(3*h-2*t)-3)+e*(3*h-t+3*j)

/-- Include the exact compatibility correction even outside the two
allowed anchor architectures; do not use truncated subtraction. -/
theorem budget_with_correction (h t k l j s e : ℤ) :
    let b := h+3*k+2*(3*l+j)
    let c := b+3*s+e
    let T := t+3*k+3*(3*l+j)
    3*b*c-T*(b+c+1) =
      earlier h t k l j s e + joint h t j e - 6*(k*(t-h)) := by
  dsimp [earlier,joint]
  ring

theorem budget (h t k l j s e : ℤ) (hc : k*(t-h)=0) :
    let b := h+3*k+2*(3*l+j)
    let c := b+3*s+e
    let T := t+3*k+3*(3*l+j)
    3*b*c-T*(b+c+1) = earlier h t k l j s e + joint h t j e := by
  simpa only [hc,mul_zero,sub_zero] using budget_with_correction h t k l j s e

/-- All sectors preceding the final joint sector have a combined
corank divisible by three. The explicit witness retains each term. -/
theorem earlier_multiple (h t k l j s e : ℤ) :
    ∃ K : ℤ, earlier h t k l j s e = 3*K := by
  refine ⟨2*k+3*k*(k-1)+2*h*k+2*k*(3*l+j)+
    l*(2*(3*h-2*t)-3)+s*(3*h-t+6*k+3*(3*l+j))+
    e*(2*k+3*l),?_⟩
  unfold earlier
  ring

/-- Every prefix of the prescribed external probes: the full earlier
sectors use K labels, and only the joint sector can waste the final
one or two directions. No separate ceiling in the earlier sectors. -/
theorem prefix_capacity (E K J : ℕ) :
    min (3*E) (3*K+J) =
      3*min E K + min (3*(E-K)) J := by
  by_cases h : E ≤ K
  · rw [Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]
    have hh : 3*E ≤ 3*K+J := by omega
    simp [Nat.min_eq_left hh]
  · have hK : K ≤ E := by omega
    rw [Nat.min_eq_right hK]
    by_cases hJ : 3*(E-K) ≤ J
    · have hh : 3*E ≤ 3*K+J := by omega
      rw [Nat.min_eq_left hh,Nat.min_eq_left hJ]
      omega
    · have hh : 3*K+J ≤ 3*E := by omega
      have hJ' : J ≤ 3*(E-K) := by omega
      rw [Nat.min_eq_right hh,Nat.min_eq_right hJ']

#print axioms budget_with_correction
#print axioms budget
#print axioms earlier_multiple
#print axioms prefix_capacity

end ResearchVerification.Friedland.SquareH2.SatelliteSectorBudget
