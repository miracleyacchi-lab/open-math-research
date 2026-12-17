import EarlyExactProportionalRound103
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
variable {G : Type} [Fintype G]

/-- Exact THIRD_GAP third-axis rounding. The first-class unrounded
quota is at least two, which permits nonnegative reconstruction in
the original integers. The strict errors are expressed before division. -/
theorem proportional_two_class_rounding103
    (Z : G → ℕ) (N₁ N₂ T : ℕ) (ht : 0<T)
    (hT : N₁+2*N₂=T) (hs : (∑ g,Z g)=T)
    (hpos : ∀ g, 2*T ≤ N₁*Z g) :
    ∃ Q₁ Q₂ : G→ℕ, (∑ g,Q₁ g)=N₁ ∧ (∑ g,Q₂ g)=N₂ ∧ ∀ g,
      Q₁ g+2*Q₂ g=Z g ∧
      (N₂*Z g)/T ≤ Q₂ g ∧ Q₂ g ≤ (N₂*Z g+T-1)/T ∧
      N₂*Z g < T*(Q₂ g+1) ∧ T*Q₂ g < N₂*Z g+T ∧
      N₁*Z g < T*(Q₁ g+2) ∧ T*Q₁ g < N₁*Z g+2*T := by
  obtain ⟨Q₂,h₂,hQ₂⟩ := exact_proportional_round103 Z N₂ T ht hs
  let Q₁ (g : G) := Z g-2*Q₂ g
  have hquota (g : G) : 2*Q₂ g ≤ Z g := by
    have h : (2*Q₂ g)*T ≤ Z g*T := calc
      _ = 2*(T*Q₂ g) := by ac_rfl
      _ ≤ 2*(N₂*Z g+T) := Nat.mul_le_mul_left 2 (hQ₂ g).2.2.2.le
      _ = (2*N₂)*Z g+2*T := by ring
      _ ≤ (2*N₂)*Z g+N₁*Z g := Nat.add_le_add_left (hpos g) _
      _ = Z g*T := by rw [←hT]; ring
    exact Nat.le_of_mul_le_mul_right h ht
  have hsplit (g : G) : Q₁ g+2*Q₂ g=Z g := Nat.sub_add_cancel (hquota g)
  have h₁ : (∑ g,Q₁ g)=N₁ := by
    have H : (∑ g,(Q₁ g+2*Q₂ g)) = ∑ g,Z g :=
      Finset.sum_congr rfl (fun g _ => hsplit g)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,h₂,hs,←hT] at H
    omega
  refine ⟨Q₁,Q₂,h₁,h₂,fun g => ?_⟩
  obtain ⟨hlo,hhi,hstrictlo,hstricthi⟩ := hQ₂ g
  have ha := congrArg (T*·) (hsplit g)
  change T*(Q₁ g+2*Q₂ g) = T*Z g at ha
  have hb := congrArg (·*Z g) hT
  change (N₁+2*N₂)*Z g = T*Z g at hb
  rw [Nat.mul_add,show T*(2*Q₂ g)=2*(T*Q₂ g) by ac_rfl] at ha
  rw [Nat.add_mul,Nat.mul_assoc] at hb
  rw [Nat.mul_add,Nat.mul_one] at hstrictlo
  refine ⟨hsplit g,hlo,hhi,?_,hstricthi,?_,?_⟩
  · rwa [Nat.mul_add,Nat.mul_one]
  · rw [Nat.mul_add, Nat.mul_comm T 2]
    omega
  · omega

#print axioms proportional_two_class_rounding103
end RectangularH3.EarlyTransport46
