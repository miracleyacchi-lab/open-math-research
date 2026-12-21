import X2QuarticNativeCompensation0245
import X2ActualHornerMoment0203
import CyclicTensorHead2320

namespace RectangularH3.X2
open Matrix G29OneTarget
open scoped TensorProduct BigOperators

variable {a b c r m n : ℕ} {H U V : Type*}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

def quarticNativeRow0245 (g : Fin a) :
    (TensorIndex a b c → ℂ) →ₗ[ℂ] (Fin b × Fin c → ℂ) where
  toFun f p := f (g,p.1,p.2)
  map_add' f h := by funext p; rfl
  map_smul' c f := by funext p; rfl

/-- One actual first-axis row followed by the actual two receiver
quotient maps. No reshuffling or evaluation at an unused label. -/
noncomputable def quarticPhysicalRead0245 (g : Fin a)
    (P : (Fin b → ℂ) →ₗ[ℂ] U) (Q : (Fin c → ℂ) →ₗ[ℂ] V) :
    (TensorIndex a b c → ℂ) →ₗ[ℂ] (U ⊗[ℂ] V) :=
  (TensorProduct.map P Q).comp ((physicalPairCoordinates2320 b c).symm.toLinearMap.comp
    (quarticNativeRow0245 g))

theorem quartic_physical_read_pure_0245 (g : Fin a)
    (P : (Fin b → ℂ) →ₗ[ℂ] U) (Q : (Fin c → ℂ) →ₗ[ℂ] V)
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z : Fin c → ℂ) :
    quarticPhysicalRead0245 g P Q (pureCyclic2258 x y z) = x g • (P y ⊗ₜ[ℂ] Q z) := by
  have h :
      (physicalPairCoordinates2320 b c).symm
        (fun p => pureCyclic2258 x y z (g,p.1,p.2)) = x g • (y ⊗ₜ[ℂ] z) := by
    apply (physicalPairCoordinates2320 b c).injective
    funext p
    simp only [LinearEquiv.apply_symm_apply,map_smul,Pi.smul_apply,smul_eq_mul,
      physical_pair_coordinates_tmul2320,pureCyclic2258,mul_assoc]
  change TensorProduct.map P Q
    ((physicalPairCoordinates2320 b c).symm (fun p => pureCyclic2258 x y z (g,p.1,p.2))) = _
  rw [h,map_smul,TensorProduct.map_tmul]

/-- Exact read-back of the (54) compensated numerator on the actual
receiver row. The correction retains its factor ε. -/
theorem literal_quartic_physical_read_0245
    (g : Fin a) (P : (Fin b → ℂ) →ₗ[ℂ] U) (Q : (Fin c → ℂ) →ₗ[ℂ] V)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : H → Fin r) (basic : Fin m → H) (pn : Fin n → Fin r)
    (s : H → ℂ) (dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
    (ε : ℂ) (h : H) (w : Fin m → ℂ) (v : Fin n → ℂ) :
    quarticPhysicalRead0245 g P Q (quarticCompensated0245 y z p basic pn s dir tilt ε h w v) =
      dir g • ((∑ j, (w j * quarticRatio0203 (s (basic j)) (s h)) • P (y (p (basic j)))) ⊗ₜ[ℂ]
          Q (z (p h))) +
      ε • ((∑ j, (v j * tilt j g) • P (y (pn j))) ⊗ₜ[ℂ] Q (z (p h))) := by
  let Z := Q (z (p h))
  let L := (TensorProduct.mk ℂ U V).flip Z
  have hL (u : U) : L u = u ⊗ₜ[ℂ] Z := rfl
  change _ = dir g • L (∑ j, (w j * quarticRatio0203 (s (basic j)) (s h)) • P (y (p (basic j)))) +
    ε • L (∑ j, (v j * tilt j g) • P (y (pn j)))
  conv_rhs =>
    rw [map_sum, map_sum]
    simp only [map_smul,hL,Z,Finset.smul_sum,← TensorProduct.smul_tmul',smul_smul]
  simp [quarticCompensated0245,map_sum,map_smul,quartic_physical_read_pure_0245,
    Finset.smul_sum,smul_smul,mul_comm,mul_left_comm]

/-- Feed the original Horner weights to the actual row of the same
compensated native matrix. The explicit hY is the literal realization of
the coefficient vector in the actual quotient of the original basic labels.
The extra evaluation label h has no extra coefficient in w. -/
theorem actual_quartic_physical_moments_0245
    (g : Fin a) (P : (Fin b → ℂ) →ₗ[ℂ] U) (Q : (Fin c → ℂ) →ₗ[ℂ] V)
    (p : H → Fin r) (basic : Fin m → H) (pn : Fin n → Fin r)
    (s : H → ℂ) (hs : Function.Injective (s ∘ basic)) :
    ∃ d : ℕ → ℂ, ∃ W : Fin (Fintype.card (Fin m)) → Fin m → ℂ,
      ∀ (a' : Fin (Fintype.card (Fin m))), 3 ≤ a'.val →
      ∀ (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) (coeff : ℕ → U)
        (_hY : ∀ j, P (y (p (basic j))) = ∑ i : Fin (Fintype.card (Fin m)),
          basicHorner0203 d (Fintype.card (Fin m)) i (s (basic j)) • coeff i.val)
        (dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ) (ε : ℂ) (h : H) (v : Fin n → ℂ),
      quarticPhysicalRead0245 g P Q
        (quarticCompensated0245 y z p basic pn s dir tilt ε h (W a') v) =
      dir g • (((s h ^ 3 - 1) • coeff a'.val + s h ^ 2 • coeff (a'.val - 1) +
          s h • coeff (a'.val - 2) + coeff (a'.val - 3)) ⊗ₜ[ℂ] Q (z (p h))) +
        ε • ((∑ j, (v j * tilt j g) • P (y (pn j))) ⊗ₜ[ℂ] Q (z (p h))) := by
  obtain ⟨d,W,hW⟩ := actual_literal_formula71_0203 (V:=U) (s ∘ basic) hs
  refine ⟨d,W,?_⟩
  intro a' ha y z coeff hY dir tilt ε h v
  rw [literal_quartic_physical_read_0245]
  have hh := (hW a' ha).2 coeff (s h)
  simp only [Function.comp_apply] at hh
  simp_rw [hY]
  rw [hh]

/-- In the same receiver quotient, the actual (71) column plus the
prescribed correction is in the image of the original tangent span.
The equality of the second factors is the original-chart Y-readback,
and is imposed for the original basic labels only. -/
theorem actual_quartic_physical_in_range_0245
    (g : Fin a) (P : (Fin b → ℂ) →ₗ[ℂ] U) (Q : (Fin c → ℂ) →ₗ[ℂ] V)
    (p : H → Fin r) (basic : Fin m → H) (pn : Fin n → Fin r)
    (s : H → ℂ) (hs : Function.Injective s) (hbasic : Function.Injective basic) :
    ∃ d : ℕ → ℂ, ∃ W : Fin (Fintype.card (Fin m)) → Fin m → ℂ,
      ∀ (a' : Fin (Fintype.card (Fin m))), 3 ≤ a'.val →
      ∀ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
        (coeff : ℕ → U)
        (_hY : ∀ j, P (y (p (basic j))) = ∑ i : Fin (Fintype.card (Fin m)),
          basicHorner0203 d (Fintype.card (Fin m)) i (s (basic j)) • coeff i.val)
        (head base dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
        (ε θ : ℂ) (_hε : ε ≠ 0) (_hθ : θ ≠ 0)
        (_hx : ∀ j i, x (p j) i = base i + (θ * ε) *
          (s j * head i + θ * (quarticSpeed0203 (s j) * dir i)))
        (_hxN : ∀ j i, x (pn j) i = head i + (θ * ε) * tilt j i)
        (h : H) (v : Fin n → ℂ)
        (_hCancel : ∀ l, (∑ j, W a' j * y (p (basic j)) l) +
          (∑ j, v j * y (pn j) l) = 0),
      dir g • (((s h ^ 3 - 1) • coeff a'.val + s h ^ 2 • coeff (a'.val - 1) +
          s h • coeff (a'.val - 2) + coeff (a'.val - 3)) ⊗ₜ[ℂ] Q (z (p h))) +
        ε • ((∑ j, (v j * tilt j g) • P (y (pn j))) ⊗ₜ[ℂ] Q (z (p h))) ∈
          (LinearMap.range (tangentMatrix x y z).mulVecLin).map (quarticPhysicalRead0245 g P Q) := by
  obtain ⟨d,W,hmom⟩ := actual_quartic_physical_moments_0245 g P Q p basic pn s (hs.comp hbasic)
  refine ⟨d,W,?_⟩
  intro a' ha x y z coeff hY head base dir tilt ε θ hε hθ hx hxN h v hCancel
  have hw := quartic_compensated_native_0245 x y z p basic pn s base head dir tilt ε θ
    hε hθ hs hx hxN h (W a') v hCancel
  exact ⟨_,hw,hmom a' ha y z coeff hY dir tilt ε h v⟩

#print axioms quartic_physical_read_pure_0245
#print axioms literal_quartic_physical_read_0245
#print axioms actual_quartic_physical_moments_0245
#print axioms actual_quartic_physical_in_range_0245
end RectangularH3.X2
