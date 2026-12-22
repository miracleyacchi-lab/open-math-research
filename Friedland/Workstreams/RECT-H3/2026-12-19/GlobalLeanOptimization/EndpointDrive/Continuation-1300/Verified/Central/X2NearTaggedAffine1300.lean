import X2NearTaggedAssemble1237

namespace RectangularH3.X2
open G29OneTarget MvPolynomial
open scoped BigOperators TensorProduct

variable {a b c r : ℕ} {G : Type*} {I J H : G → Type*}
variable {m n d : G → ℕ} [∀ g, Fintype (J g)] [∀ g, DecidableEq (J g)]

/-- Off-target terms are restored in the *same* column; ordinary
target tags do not depend on carry. The two dummy variables here are
not identifications with the paper's other two degeneration parameters. -/
theorem near_tagged_affine_read1237
    (recv : G → Fin a)
    (P : (g : G) → (Fin b → ℂ) →ₗ[ℂ] (I g → ℂ))
    (Q : (g : G) → (Fin c → ℂ) →ₗ[ℂ] (J g → ℂ))
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : (g : G) → H g → Fin r) (basic : (g : G) → Fin (m g) → H g)
    (pn : (g : G) → Fin (n g) → Fin r) (s : (g : G) → H g → ℂ)
    (tilt : (g : G) → Fin (n g) → Fin a → ℂ)
    (w : (g : G) → Fin (d g) → Fin (m g) → ℂ)
    (v : (g : G) → Fin (d g) → Fin (n g) → ℂ) :
    let L := nearTaggedMatrix1237 recv P Q y z p basic pn s tilt w v
    let M : Matrix (Σ g, I g × J g) (Σ g, H g ⊕ (Fin (d g) × H g))
        (MvPolynomial (Fin 3) ℂ) :=
      fun i j => C (L 0 i j) + X 2 * C (L 1 i j - L 0 i j)
    ∀ x, M.map (eval x) = L (x 2) := by
  intro L M x
  ext i j
  obtain ⟨g,q⟩ := j
  cases q with
  | inl h =>
    have hh (ρ : ℂ) : L ρ i ⟨g, Sum.inl h⟩ = L 0 i ⟨g, Sum.inl h⟩ := rfl
    change eval x (C (L 0 i ⟨g, Sum.inl h⟩) +
      X 2 * C (L 1 i ⟨g, Sum.inl h⟩ - L 0 i ⟨g, Sum.inl h⟩)) = L (x 2) i ⟨g, Sum.inl h⟩
    have hOne := hh 1
    have hX := hh (x 2)
    simp only [hOne,hX,sub_self,C_0,mul_zero,add_zero,eval_C]
  | inr h =>
    let dir (g : G) : Fin a → ℂ := Pi.single (recv g) 1
    let A := nearAllReceiverPhysical0945 recv P Q y z p basic pn s dir tilt w v
    have hA (ρ : ℂ) : L ρ i ⟨g, Sum.inr h⟩ = A ρ i ⟨g, Sum.inr h⟩ := rfl
    change eval x (C (L 0 i ⟨g, Sum.inr h⟩) +
      X 2 * C (L 1 i ⟨g, Sum.inr h⟩ - L 0 i ⟨g, Sum.inr h⟩)) = L (x 2) i ⟨g, Sum.inr h⟩
    simp_rw [hA]
    have hr := near_all_receiver_physical_read0945 recv P Q y z p basic pn s dir tilt w v x
    exact congrFun (congrFun hr i) ⟨g, Sum.inr h⟩


#print axioms near_tagged_affine_read1237
end RectangularH3.X2
