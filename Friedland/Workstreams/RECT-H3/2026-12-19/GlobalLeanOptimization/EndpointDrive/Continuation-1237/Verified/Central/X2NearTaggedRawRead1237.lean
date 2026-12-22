import X2NearTaggedAssemble1237

namespace RectangularH3.X2
open MvPolynomial
open scoped BigOperators Matrix

variable {a r : ℕ} {G σ : Type*} {I J H : G → Type*}
variable {m n d : G → ℕ} [∀ g, Fintype (J g)] [∀ g, DecidableEq (J g)]

/-- The algebraic expression for the true projected columns. All raw
entries, including the carry coefficients and both original projected
factors, belong to this one polynomial ring. -/
noncomputable def nearTaggedRawMatrix1237
    (recv : G → Fin a)
    (Y : (g : G) → Fin r → I g → MvPolynomial σ ℂ)
    (Z : (g : G) → Fin r → J g → MvPolynomial σ ℂ)
    (p : (g : G) → H g → Fin r) (basic : (g : G) → Fin (m g) → H g)
    (pn : (g : G) → Fin (n g) → Fin r)
    (s : (g : G) → H g → MvPolynomial σ ℂ)
    (tilt : (g : G) → Fin (n g) → Fin a → MvPolynomial σ ℂ)
    (w : (g : G) → Fin (d g) → Fin (m g) → MvPolynomial σ ℂ)
    (v : (g : G) → Fin (d g) → Fin (n g) → MvPolynomial σ ℂ)
    (ρ : MvPolynomial σ ℂ) :
    Matrix (Σ g, I g × J g) (Σ g, H g ⊕ (Fin (d g) × H g)) (MvPolynomial σ ℂ) :=
  fun i j => let e : Fin a → ℂ := Pi.single (recv j.1) 1
    j.2.elim
      (fun h => C (e (recv i.1)) * Y i.1 (p j.1 h) i.2.1 * Z i.1 (p j.1 h) i.2.2)
      (fun q => let t := s j.1 q.2
        (C (e (recv i.1)) * (∑ k, let u := s j.1 (basic j.1 k)
          w j.1 q.1 k * ((t^3-1) + t^2*u + t*u^2 + u^3) *
            Y i.1 (p j.1 (basic j.1 k)) i.2.1) +
        ρ * (∑ k, v j.1 q.1 k * tilt j.1 k (recv i.1) * Y i.1 (pn j.1 k) i.2.1)) *
          Z i.1 (p j.1 q.2) i.2.2)

/-- Exact polynomial readback also for raw quotient *numerators*: any
cleared P and Q determinants multiply the whole row by their product.
This permits direct use of the native quotient pivots rather than fixing
different real frames for different polynomial evaluations. -/
theorem near_tagged_raw_read1237 {b c : ℕ}
    (recv : G → Fin a)
    (P : (g : G) → (Fin b → ℂ) →ₗ[ℂ] (I g → ℂ))
    (Q : (g : G) → (Fin c → ℂ) →ₗ[ℂ] (J g → ℂ))
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (Y : (g : G) → Fin r → I g → MvPolynomial σ ℂ)
    (Z : (g : G) → Fin r → J g → MvPolynomial σ ℂ)
    (p : (g : G) → H g → Fin r) (basic : (g : G) → Fin (m g) → H g)
    (pn : (g : G) → Fin (n g) → Fin r)
    (s : (g : G) → H g → MvPolynomial σ ℂ)
    (tilt : (g : G) → Fin (n g) → Fin a → MvPolynomial σ ℂ)
    (w : (g : G) → Fin (d g) → Fin (m g) → MvPolynomial σ ℂ)
    (v : (g : G) → Fin (d g) → Fin (n g) → MvPolynomial σ ℂ)
    (ρ : MvPolynomial σ ℂ) (x : σ → ℂ) (dP dQ : G → ℂ)
    (hY : ∀ g h i, eval x (Y g h i) = dP g * P g (y h) i)
    (hZ : ∀ g h j, eval x (Z g h j) = dQ g * Q g (z h) j)
    (i : Σ g, I g × J g) (j : Σ g, H g ⊕ (Fin (d g) × H g)) :
    eval x (nearTaggedRawMatrix1237 recv Y Z p basic pn s tilt w v ρ i j) =
      (dP i.1 * dQ i.1) * nearTaggedMatrix1237 recv P Q y z p basic pn
        (fun g h => eval x (s g h)) (fun g k h => eval x (tilt g k h))
        (fun g l k => eval x (w g l k)) (fun g l k => eval x (v g l k)) (eval x ρ) i j := by
  obtain ⟨g,h⟩ := j
  cases h with
  | inl h =>
    simp only [nearTaggedRawMatrix1237, nearTaggedMatrix1237, nearTaggedColumn1237,
      Sum.elim_inl, map_mul, eval_C, hY, hZ, quartic_physical_read_pure_0245,
      map_smul, Pi.smul_apply, smul_eq_mul, actual_receiver_tmul_0134]
    ring
  | inr q =>
    simp only [nearTaggedRawMatrix1237, nearTaggedMatrix1237, nearTaggedColumn1237,
      Sum.elim_inr, map_mul, map_add, map_sub, map_pow, map_one, map_sum, eval_C, hY, hZ,
      literal_quartic_physical_read_0245, quartic_ratio_literal_0203, map_smul,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, actual_receiver_tmul_0134, Finset.sum_apply]
    let T := eval x (s g q.2)
    let U (k : Fin (m g)) := eval x (s g (basic g k))
    let F (k : Fin (m g)) := eval x (w g q.1 k) *
      ((T^3-1) + T^2*U k + T*U k^2 + U k^3)
    let B (k : Fin (m g)) := P i.1 (y (p g (basic g k))) i.2.1
    let C₁ (k : Fin (n g)) := eval x (v g q.1 k) * eval x (tilt g k (recv i.1))
    let B₁ (k : Fin (n g)) := P i.1 (y (pn g k)) i.2.1
    have hmain : (∑ k, F k * (dP i.1 * B k)) = dP i.1 * ∑ k, F k * B k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have htail : (∑ k, C₁ k * (dP i.1 * B₁ k)) = dP i.1 * ∑ k, C₁ k * B₁ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    let d := (Pi.single (recv g) 1 : Fin a → ℂ) (recv i.1)
    let W := Q i.1 (z (p g q.2)) i.2.2
    change (d * (∑ k, F k * (dP i.1 * B k)) +
      eval x ρ * (∑ k, C₁ k * (dP i.1 * B₁ k))) * (dQ i.1 * W) = _
    rw [hmain,htail]
    ring

#print axioms near_tagged_raw_read1237
end RectangularH3.X2
