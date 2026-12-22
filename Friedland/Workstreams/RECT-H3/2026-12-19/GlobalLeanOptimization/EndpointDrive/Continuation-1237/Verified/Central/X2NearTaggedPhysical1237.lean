import X2AllReceiverRead0945

namespace RectangularH3.X2
open G29OneTarget
open scoped BigOperators TensorProduct

variable {a b c r : ℕ} {G : Type*} {I J H : G → Type*}
variable {m n d : G → ℕ} [∀ g, Fintype (J g)] [∀ g, DecidableEq (J g)]

/-- The ordinary column on the original point is its first arm in the
*target* coordinate, not the untagged product evaluated in all receivers.
The numbered column retains its native next-owner correction. -/
noncomputable def nearTaggedColumn1237
    (recv : G → Fin a)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : (g : G) → H g → Fin r) (basic : (g : G) → Fin (m g) → H g)
    (pn : (g : G) → Fin (n g) → Fin r) (s : (g : G) → H g → ℂ)
    (tilt : (g : G) → Fin (n g) → Fin a → ℂ)
    (w : (g : G) → Fin (d g) → Fin (m g) → ℂ)
    (v : (g : G) → Fin (d g) → Fin (n g) → ℂ)
    (ρ : ℂ) (j : Σ g, H g ⊕ (Fin (d g) × H g)) :
    TensorIndex a b c → ℂ :=
  let e : Fin a → ℂ := Pi.single (recv j.1) 1
  j.2.elim
    (fun h => pureCyclic2258 e (y (p j.1 h)) (z (p j.1 h)))
    (fun q => quarticCompensated0245 y z (p j.1) (basic j.1) (pn j.1)
      (s j.1) e (tilt j.1) ρ q.2 (w j.1 q.1) (v j.1 q.1))

/-- The actual projected entry of the ordinary first arm has exactly the
target tag. At zero carry the numbered columns have the same tag; no
assumption about off-target projected second or third factors is needed. -/
theorem near_tagged_zero_read1237
    (recv : G → Fin a)
    (P : (g : G) → (Fin b → ℂ) →ₗ[ℂ] (I g → ℂ))
    (Q : (g : G) → (Fin c → ℂ) →ₗ[ℂ] (J g → ℂ))
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : (g : G) → H g → Fin r) (basic : (g : G) → Fin (m g) → H g)
    (pn : (g : G) → Fin (n g) → Fin r) (s : (g : G) → H g → ℂ)
    (tilt : (g : G) → Fin (n g) → Fin a → ℂ)
    (w : (g : G) → Fin (d g) → Fin (m g) → ℂ)
    (v : (g : G) → Fin (d g) → Fin (n g) → ℂ)
    (i : Σ g, I g × J g) (j : Σ g, H g ⊕ (Fin (d g) × H g)) :
    actualReceiverEquiv0134 (quarticPhysicalRead0245 (recv i.1) (P i.1) (Q i.1)
      (nearTaggedColumn1237 recv y z p basic pn s tilt w v 0 j)) i.2 =
    ((Pi.single (recv j.1) 1 : Fin a → ℂ) (recv i.1)) *
      nearAllReceiverPhysical0945 recv P Q y z p basic pn s (fun _ _ => 1) tilt w v 0 i j := by
  obtain ⟨g,h⟩ := j
  cases h with
  | inl h =>
    simp [nearTaggedColumn1237, nearAllReceiverPhysical0945, nearNativePhysical0922,
      quartic_physical_read_pure_0245, map_smul, actual_receiver_tmul_0134]
  | inr q =>
    simp [nearTaggedColumn1237, nearAllReceiverPhysical0945, nearNativePhysical0922,
      literal_quartic_physical_read_0245, map_smul]

#print axioms near_tagged_zero_read1237
end RectangularH3.X2
