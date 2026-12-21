import X2QuarticNativeSecant0245

namespace RectangularH3.X2
open Matrix G29OneTarget
open scoped BigOperators

variable {a b c r m n : ℕ} {H : Type*}

/-- The (71) raw numerator plus the exact next-owner correction. The
first sum is over the basic label injection; h can be an extra mark. -/
noncomputable def quarticCompensated0245
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : H → Fin r) (basic : Fin m → H) (pn : Fin n → Fin r)
    (s : H → ℂ) (dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
    (ε : ℂ) (h : H) (w : Fin m → ℂ) (v : Fin n → ℂ) : TensorIndex a b c → ℂ :=
  (∑ j, w j • pureCyclic2258 (fun i => quarticRatio0203 (s (basic j)) (s h) * dir i)
      (y (p (basic j))) (z (p h))) +
    ε • (∑ j, v j • pureCyclic2258 (tilt j) (y (pn j)) (z (p h)))

/-- (54) on the original marks, with δ=θε. The correction uses the
original next-owner arms and assumes exactly the equality of the two Y
banks required by the local kernel. Neither ε=0 nor θ=0 is asserted to
give a span inclusion in the original tangent matrix. -/
theorem quartic_compensated_native_0245
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : H → Fin r) (basic : Fin m → H) (pn : Fin n → Fin r)
    (s : H → ℂ) (base head dir : Fin a → ℂ) (tilt : Fin n → Fin a → ℂ)
    (ε θ : ℂ) (hε : ε ≠ 0) (hθ : θ ≠ 0) (hs : Function.Injective s)
    (hx : ∀ j i, x (p j) i = base i + (θ * ε) *
      (s j * head i + θ * (quarticSpeed0203 (s j) * dir i)))
    (hxN : ∀ j i, x (pn j) i = head i + (θ * ε) * tilt j i)
    (h : H) (w : Fin m → ℂ) (v : Fin n → ℂ)
    (hCancel : ∀ l, (∑ j, w j * y (p (basic j)) l) +
                     (∑ j, v j * y (pn j) l) = 0) :
    quarticCompensated0245 y z p basic pn s dir tilt ε h w v ∈
      LinearMap.range (tangentMatrix x y z).mulVecLin := by
  classical
  let S := LinearMap.range (tangentMatrix x y z).mulVecLin
  let C (j : Fin m) := pureCyclic2258
    (fun i => head i + θ * quarticRatio0203 (s (basic j)) (s h) * dir i)
    (y (p (basic j))) (z (p h))
  let D (j : Fin n) := pureCyclic2258 (x (pn j)) (y (pn j)) (z (p h))
  have hC : (∑ j, w j • C j) ∈ S := S.sum_mem fun j _ =>
    S.smul_mem (w j) (quartic_native_secant_0245 x y z p s base head dir
      (θ * ε) θ (mul_ne_zero hθ hε) hs hx (basic j) h)
  have hD : (∑ j, v j • D j) ∈ S := S.sum_mem fun j _ =>
    S.smul_mem (v j) (third_arm_mem2258 x y z (pn j) (p h))
  have he : (∑ j, w j • C j) + (∑ j, v j • D j) =
      θ • quarticCompensated0245 y z p basic pn s dir tilt ε h w v := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      C,D,pureCyclic2258,quarticCompensated0245,hxN]
    let R (j : Fin m) := quarticRatio0203 (s (basic j)) (s h)
    let Y (j : Fin m) := y (p (basic j)) q.2.1
    let YN (j : Fin n) := y (pn j) q.2.1
    let Z := z (p h) q.2.2
    let e := head q.1
    let g := dir q.1
    let T (j : Fin n) := tilt j q.1
    change (∑ j, w j * ((e + θ * R j * g) * Y j * Z)) +
        (∑ j, v j * ((e + θ * ε * T j) * YN j * Z)) =
      θ * ((∑ j, w j * (R j * g * Y j * Z)) +
        ε * (∑ j, v j * (T j * YN j * Z)))
    have h1 : (∑ j, w j * ((e + θ * R j * g) * Y j * Z)) =
        e * Z * (∑ j, w j * Y j) + θ * (∑ j, w j * (R j * g * Y j * Z)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 : (∑ j, v j * ((e + θ * ε * T j) * YN j * Z)) =
        e * Z * (∑ j, v j * YN j) + θ * ε * (∑ j, v j * (T j * YN j * Z)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h1,h2]
    calc
      _ = e * Z * ((∑ j, w j * Y j) + (∑ j, v j * YN j)) +
          θ * ((∑ j, w j * (R j * g * Y j * Z)) +
            ε * (∑ j, v j * (T j * YN j * Z))) := by ring
      _ = _ := by
        rw [show (∑ j, w j * Y j) + (∑ j, v j * YN j) = 0 from hCancel q.2.1]
        ring
  have hh := S.add_mem hC hD
  rw [he] at hh
  have hi := S.smul_mem θ⁻¹ hh
  rw [smul_smul,inv_mul_cancel₀ hθ,one_smul] at hi
  exact hi

#print axioms quartic_compensated_native_0245
end RectangularH3.X2
