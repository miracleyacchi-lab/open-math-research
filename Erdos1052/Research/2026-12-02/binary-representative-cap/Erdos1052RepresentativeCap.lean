import Mathlib

/- Elementary candidates only; not compiled in the current environment. -/
namespace Erdos1052RepresentativeCap

theorem allowed_transition : ∀ (x : Fin 5) (b : Bool),
    let m : ℕ := if b then 3 else 2
    let y := (m * x.val + 4) % 5
    (1 ≤ x.val ∧ x.val ≤ 3 ∧ 1 ≤ y ∧ y ≤ 3) →
    ((x.val = 1 ∧ y = 1 ∧ b = false) ∨
     (x.val = 1 ∧ y = 2 ∧ b = true) ∨
     (x.val = 2 ∧ y = 3 ∧ b = false) ∨
     (x.val = 3 ∧ y = 3 ∧ b = true)) := by
  decide

theorem marker_bound (Q L A C : ℕ) (hL : L ≤ Q + 3)
    (hA : A ≤ 2 * L + Q + 4) (hC : C ≤ 6 * A) :
    C ≤ 18 * Q + 60 := by omega

theorem controlling_parameter_le_a (X B a Y : ℕ)
    (hY : 2 * X ≤ Y) (hB : B + Y ≤ a) : X + B ≤ a := by omega

#print axioms allowed_transition
#print axioms marker_bound
#print axioms controlling_parameter_le_a
end Erdos1052RepresentativeCap
