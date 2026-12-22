import X2NearTaggedPhysical1237

namespace RectangularH3.X2
open G29OneTarget
open scoped BigOperators TensorProduct

variable {a b c r : ℕ} {G : Type*} {I J H : G → Type*}
variable {m n d : G → ℕ} [∀ g, Fintype (J g)] [∀ g, DecidableEq (J g)]

/-- The tagged ordinary first arms and the compensated native secants
are in the range of one original tangent matrix, not in individually
chosen tangent spaces. -/
theorem near_tagged_all_native_mem1237
    (recv : G → Fin a)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : (g : G) → H g → Fin r) (basic : (g : G) → Fin (m g) → H g)
    (pn : (g : G) → Fin (n g) → Fin r) (s : (g : G) → H g → ℂ)
    (tilt : (g : G) → Fin (n g) → Fin a → ℂ)
    (w : (g : G) → Fin (d g) → Fin (m g) → ℂ)
    (v : (g : G) → Fin (d g) → Fin (n g) → ℂ)
    (x : Fin r → Fin a → ℂ)
    (base head : G → Fin a → ℂ)
    (ρ θ : ℂ) (hρ : ρ ≠ 0) (hθ : θ ≠ 0)
    (hs : ∀ g, Function.Injective (s g))
    (hx : ∀ g j i, x (p g j) i = base g i + (θ * ρ) *
      (s g j * head g i + θ * (quarticSpeed0203 (s g j) * (Pi.single (recv g) 1 : Fin a → ℂ) i)))
    (hxN : ∀ g j i, x (pn g j) i = head g i + (θ * ρ) * tilt g j i)
    (hCancel : ∀ g l f, (∑ j, w g l j * y (p g (basic g j)) f) +
        (∑ j, v g l j * y (pn g j) f) = 0)
    (j : Σ g, H g ⊕ (Fin (d g) × H g)) :
    nearTaggedColumn1237 recv y z p basic pn s tilt w v ρ j ∈
      LinearMap.range (tangentMatrix x y z).mulVecLin := by
  obtain ⟨g,h⟩ := j
  cases h with
  | inl h => exact first_arm_mem2258 x y z (p g h) (Pi.single (recv g) 1)
  | inr q =>
    exact quartic_compensated_native_0245 x y z (p g) (basic g) (pn g)
      (s g) (base g) (head g) (Pi.single (recv g) 1) (tilt g) ρ θ hρ hθ
      (hs g) (hx g) (hxN g) q.2 (w g q.1) (v g q.1) (hCancel g q.1)

/-- Literal projected all-target matrix. The row projection always uses
the receiving frame, including on a column from a different target. -/
noncomputable def nearTaggedMatrix1237
    (recv : G → Fin a)
    (P : (g : G) → (Fin b → ℂ) →ₗ[ℂ] (I g → ℂ))
    (Q : (g : G) → (Fin c → ℂ) →ₗ[ℂ] (J g → ℂ))
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : (g : G) → H g → Fin r) (basic : (g : G) → Fin (m g) → H g)
    (pn : (g : G) → Fin (n g) → Fin r) (s : (g : G) → H g → ℂ)
    (tilt : (g : G) → Fin (n g) → Fin a → ℂ)
    (w : (g : G) → Fin (d g) → Fin (m g) → ℂ)
    (v : (g : G) → Fin (d g) → Fin (n g) → ℂ)
    (ρ : ℂ) :
    Matrix (Σ g, I g × J g) (Σ g, H g ⊕ (Fin (d g) × H g)) ℂ :=
  fun i j => actualReceiverEquiv0134
    (quarticPhysicalRead0245 (recv i.1) (P i.1) (Q i.1)
      (nearTaggedColumn1237 recv y z p basic pn s tilt w v ρ j)) i.2

/-- If the local full receiver hypotheses are proved at one physical
configuration, no additional hypothesis on off-target ordinary columns
is needed: their annihilation is literal support of the first arm. -/
theorem near_tagged_zero_transpose_injective1237
    [Fintype G] [∀ g, Fintype (I g)]
    (recv : G → Fin a)
    (P : (g : G) → (Fin b → ℂ) →ₗ[ℂ] (I g → ℂ))
    (Q : (g : G) → (Fin c → ℂ) →ₗ[ℂ] (J g → ℂ))
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : (g : G) → H g → Fin r) (basic : (g : G) → Fin (m g) → H g)
    (pn : (g : G) → Fin (n g) → Fin r) (s : (g : G) → H g → ℂ)
    (tilt : (g : G) → Fin (n g) → Fin a → ℂ)
    (w : (g : G) → Fin (d g) → Fin (m g) → ℂ)
    (v : (g : G) → Fin (d g) → Fin (n g) → ℂ)
    (hRecv : Function.Injective recv)
    (hLocal : ∀ g, Function.Injective (nearNativePhysical0922 (recv g) (P g) (Q g) y z
      (p g) (basic g) (pn g) (s g) (Pi.single (recv g) 1) (tilt g) (w g) (v g) 0).transpose.mulVec) :
    Function.Injective (nearTaggedMatrix1237 recv P Q y z p basic pn s tilt w v 0).transpose.mulVec := by
  classical
  let L := nearTaggedMatrix1237 recv P Q y z p basic pn s tilt w v 0
  let D (g : G) := nearNativePhysical0922 (recv g) (P g) (Q g) y z
    (p g) (basic g) (pn g) (s g) (Pi.single (recv g) 1) (tilt g) (w g) (v g) 0
  have hDiag (g : G) (i : I g × J g) (j : H g ⊕ (Fin (d g) × H g)) :
      L ⟨g,i⟩ ⟨g,j⟩ = D g i j := by
    change actualReceiverEquiv0134
      (quarticPhysicalRead0245 (recv g) (P g) (Q g)
        (nearTaggedColumn1237 recv y z p basic pn s tilt w v 0 ⟨g,j⟩)) i = _
    rw [near_tagged_zero_read1237 recv P Q y z p basic pn s tilt w v ⟨g,i⟩ ⟨g,j⟩]
    cases j with
    | inl h => simp [D, nearAllReceiverPhysical0945, nearNativePhysical0922]
    | inr q =>
      simp [D, nearAllReceiverPhysical0945, nearNativePhysical0922,
        literal_quartic_physical_read_0245]
  have hOff (g e : G) (h : g ≠ e) (i : I g × J g)
      (j : H e ⊕ (Fin (d e) × H e)) : L ⟨g,i⟩ ⟨e,j⟩ = 0 := by
    change actualReceiverEquiv0134
      (quarticPhysicalRead0245 (recv g) (P g) (Q g)
        (nearTaggedColumn1237 recv y z p basic pn s tilt w v 0 ⟨e,j⟩)) i = _
    rw [near_tagged_zero_read1237 recv P Q y z p basic pn s tilt w v ⟨g,i⟩ ⟨e,j⟩]
    have h' : recv g ≠ recv e := fun eq => h (hRecv eq)
    simp [Pi.single_eq_of_ne h']
  have hComp (x : (Σ g, I g × J g) → ℂ) (g : G)
      (j : H g ⊕ (Fin (d g) × H g)) :
      L.transpose.mulVec x ⟨g,j⟩ = (D g).transpose.mulVec (fun i => x ⟨g,i⟩) j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Finset.sum_eq_single g]
    · simp_rw [hDiag]
    · intro e _ he
      simp_rw [hOff e g he, zero_mul]
      exact Finset.sum_const_zero
    · simp
  intro x z hx
  funext i
  obtain ⟨g,i⟩ := i
  have eq : (D g).transpose.mulVec (fun i => x ⟨g,i⟩) =
      (D g).transpose.mulVec (fun i => z ⟨g,i⟩) := by
    funext j
    rw [← hComp x, ← hComp z]
    exact congrFun hx ⟨g,j⟩
  exact congrFun (hLocal g eq) i

#print axioms near_tagged_all_native_mem1237
#print axioms near_tagged_zero_transpose_injective1237
end RectangularH3.X2
