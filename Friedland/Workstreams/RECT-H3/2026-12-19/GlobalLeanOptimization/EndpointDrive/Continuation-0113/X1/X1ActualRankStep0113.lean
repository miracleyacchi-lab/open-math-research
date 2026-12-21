import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

namespace RectangularH3.X1

/-- The exact rank calculation for one exchange of same-cardinality subsets.
The witness supplies the actual pair, their join, and a lower subspace of
their intersection. No genericity or permutation invariance is assumed. -/
theorem swap_midpoint_of_submodule_witness0113
    {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (P Q U T : Submodule 𝕜 V) (base before center after : ℕ)
    (hu : P ⊔ Q = U) (ht : T ≤ P ⊓ Q)
    (hp : Module.finrank 𝕜 P = base + center)
    (hq : Module.finrank 𝕜 Q = base + center)
    (hU : Module.finrank 𝕜 U = base + after)
    (hT : Module.finrank 𝕜 T = base + before) :
    (after : ℤ) - center ≤ (center : ℤ) - before := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hm := Submodule.finrank_mono ht
  rw [hu,hU,hp,hq] at h
  rw [hT] at hm
  omega

/-- The two geometric rank readings and the second X.2 receiver inequality
imply the exceptional all-label rank bound, without unsigned subtraction
being silently used in the intermediate calculation. -/
theorem exceptional_whole_count_from_x1_0113
    (K B ℓ δ p dimJ dimH dimSum : ℕ)
    (hB : B ≤ K)
    (h0 : dimH + δ = K * ℓ)
    (h1 : dimJ = (K-B) * ℓ)
    (h2 : dimJ ≤ dimSum)
    (h3 : p + B*ℓ ≤ δ) : p ≤ dimSum - dimH := by
  have hb : B * ℓ ≤ K * ℓ := Nat.mul_le_mul_right ℓ hB
  rw [Nat.sub_mul] at h1
  omega

end RectangularH3.X1
#print axioms RectangularH3.X1.swap_midpoint_of_submodule_witness0113
#print axioms RectangularH3.X1.exceptional_whole_count_from_x1_0113
