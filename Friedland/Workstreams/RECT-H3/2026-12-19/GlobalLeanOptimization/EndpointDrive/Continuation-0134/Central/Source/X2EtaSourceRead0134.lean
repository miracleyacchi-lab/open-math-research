import X2LiteralDonor0134
import Mathlib.Tactic.Ring

namespace RectangularH3.X2

open scoped BigOperators

variable {K B E I J Q T : Type*} [Field K] [Fintype B]

/-- §8.50: zero speed at the basic marks and η⁻¹ at every external
evaluation mark; original slopes and physical projected factors unchanged. -/
def secondaryBoost0134 (D : LiteralDonor0134 K B E I J) (η : K) :
    LiteralDonor0134 K B E I J :=
  { D with speed := Sum.elim (fun _ => 0) (fun _ => η⁻¹) }

omit [Fintype B] in
theorem ordinary_secondary_boost0134 (D : LiteralDonor0134 K B E I J) (η : K)
    (h : B⊕E) : ordinary0134 (secondaryBoost0134 D η) h = ordinary0134 D h := rfl

/-- The rescaled secondary column is already exactly its signed
D(s_h) form for η≠0. No extra-anchor coincidence is used yet. -/
theorem eta_scaled_original_difference0134 (D : LiteralDonor0134 K B E I J)
    {η : K} (hη : η≠0) (h : E) (w : B → K) (u : I×J) :
    η*primaryDifference0134 (secondaryBoost0134 D η) (.inr h) w u =
      secondaryDifference0134 D (D.slope (.inr h)) h w u := by
  unfold primaryDifference0134 secondaryDifference0134 slopeDiagonal0113
  simp only [secondaryBoost0134,Sum.elim_inl,Sum.elim_inr]
  rw [← mul_assoc,Finset.mul_sum,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = -(η*η⁻¹)*(w l*(D.slope (.inl l)-D.slope (.inr h))⁻¹*D.y (.inl l) u.1) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hη,neg_one_mul]

/-- After the q ordinary secondary evaluation marks collide at s₀,
only their own evaluation slope changes. The optional special mark
has its own original untouched slope. -/
def secondaryCollision0134 (D : LiteralDonor0134 K B (Q ⊕ T) I J) (s₀ : K) :
    LiteralDonor0134 K B (Q ⊕ T) I J :=
  ⟨(fun
      | .inl l => D.slope (.inl l)
      | .inr (.inl _) => s₀
      | .inr (.inr t) => D.slope (.inr (.inr t))), D.speed,D.y,D.z⟩

theorem original_q_collision_readback0134 (D : LiteralDonor0134 K B (Q ⊕ T) I J)
    {η : K} (hη : η≠0) (s₀ : K) (q : Q) (w : B → K) (u : I×J) :
    η*primaryDifference0134 (secondaryBoost0134 (secondaryCollision0134 D s₀) η)
      (.inr (.inl q)) w u =
      secondaryDifference0134 D s₀ (.inl q) w u := by
  rw [eta_scaled_original_difference0134 _ hη]
  rfl

theorem original_star_collision_readback0134 (D : LiteralDonor0134 K B (Q ⊕ T) I J)
    {η : K} (hη : η≠0) (s₀ : K) (t : T) (w : B → K) (u : I×J) :
    η*primaryDifference0134 (secondaryBoost0134 (secondaryCollision0134 D s₀) η)
      (.inr (.inr t)) w u =
      secondaryDifference0134 D (D.slope (.inr (.inr t))) (.inr t) w u := by
  rw [eta_scaled_original_difference0134 _ hη]
  rfl

#print axioms eta_scaled_original_difference0134
#print axioms original_q_collision_readback0134
#print axioms original_star_collision_readback0134

end RectangularH3.X2
