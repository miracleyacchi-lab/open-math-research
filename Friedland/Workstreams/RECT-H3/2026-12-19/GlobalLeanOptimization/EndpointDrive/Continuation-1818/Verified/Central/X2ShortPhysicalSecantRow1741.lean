import X2QuarticPhysicalRow0245
import X2LiteralDonor0134

namespace RectangularH3.X2
open G29OneTarget
open scoped TensorProduct BigOperators

/-- Both original outgoing velocities of (54), read at the SAME physical
receiver. The local correction coefficient is the genuine δ/θ, never
discarded before specializing. For a basic mark the B contribution is
literally zero, even on the first-arm diagonal. -/
theorem short_physical_secant_row1741
    {a b c r : ℕ} {B E N U V : Type*} [Fintype B] [Fintype N]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (g : Fin a) (P : (Fin b → ℂ) →ₗ[ℂ] U) (Q : (Fin c → ℂ) →ₗ[ℂ] V)
    (y : Fin r→Fin b→ℂ) (z : Fin r→Fin c→ℂ) (p : B⊕E→Fin r) (pn : N→Fin r)
    (s va : B⊕E→ℂ) (dirA dirB : Fin a→ℂ) (tilt : N→Fin a→ℂ)
    (η θ δ : ℂ) (h : B⊕E) (w : B→ℂ) (v : N→ℂ) :
    let vb : B⊕E → ℂ := Sum.elim (fun _ => 0) (fun _ => η⁻¹)
    let vel := fun j i => va j * dirA i + vb j * dirB i
    let C := (∑ j, w j • pureCyclic2258 (fun i => (vel (.inl j) i-vel h i)/(s (.inl j)-s h))
          (y (p (.inl j))) (z (p h))) +
      (δ/θ) • (∑ j, v j • pureCyclic2258 (tilt j) (y (pn j)) (z (p h)))
    let LA : U := ∑ j, (w j * ((va (.inl j)-va h)/(s (.inl j)-s h))) • P (y (p (.inl j)))
    let LB : U := ∑ j, (w j * (s (.inl j)-s h)⁻¹) • P (y (p (.inl j)))
    let Corr : U := ∑ j, (v j * tilt j g) • P (y (pn j))
    quarticPhysicalRead0245 g P Q C =
      (dirA g • LA - (vb h * dirB g) • LB + (δ/θ) • Corr) ⊗ₜ[ℂ] Q (z (p h)) := by
  intro vb vel C LA LB Corr
  let Z := Q (z (p h))
  let L := (TensorProduct.mk ℂ U V).flip Z
  have hL (u : U) : L u = u ⊗ₜ[ℂ] Z := rfl
  change _ = L (dirA g • LA - (vb h * dirB g) • LB + (δ/θ) • Corr)
  have he (j : B) : w j * ((vel (.inl j) g-vel h g)/(s (.inl j)-s h)) =
      dirA g * (w j * ((va (.inl j)-va h)/(s (.inl j)-s h))) -
        (vb h * dirB g) * (w j * (s (.inl j)-s h)⁻¹) := by
    change w j * ((va (.inl j) * dirA g + 0 * dirB g -
        (va h * dirA g + vb h * dirB g))/(s (.inl j)-s h)) = _
    simp only [div_eq_mul_inv]
    ring
  let ac (j : B) : ℂ := dirA g * (w j * ((va (.inl j)-va h)/(s (.inl j)-s h)))
  let bc (j : B) : ℂ := (vb h * dirB g) * (w j * (s (.inl j)-s h)⁻¹)
  let cc (j : B) : ℂ := w j * ((vel (.inl j) g-vel h g)/(s (.inl j)-s h))
  let Y (j : B) : U := P (y (p (.inl j)))
  let YN (j : N) : U := P (y (pn j))
  have hmain : (∑ j, cc j • Y j) = dirA g • LA - (vb h * dirB g) • LB := by
    simp only [LA,LB,Finset.smul_sum,smul_smul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change cc j • Y j = ac j • Y j - bc j • Y j
    rw [show cc j = ac j - bc j from he j, sub_smul]
  have htail : (∑ j, (δ/θ * v j * tilt j g) • YN j) = (δ/θ) • Corr := by
    simp only [Corr, Finset.smul_sum, smul_smul, mul_assoc, YN]
  have hfull : (∑ j, cc j • Y j) + (∑ j, (δ/θ * v j * tilt j g) • YN j) =
      dirA g • LA - (vb h * dirB g) • LB + (δ/θ) • Corr := congrArg₂ (· + ·) hmain htail
  rw [← hfull]
  simp only [C, map_add, map_smul, map_sum, quartic_physical_read_pure_0245,
    Finset.smul_sum, smul_smul, cc, Y, YN, mul_assoc]
  simp only [hL, Z]

#print axioms short_physical_secant_row1741
end RectangularH3.X2
