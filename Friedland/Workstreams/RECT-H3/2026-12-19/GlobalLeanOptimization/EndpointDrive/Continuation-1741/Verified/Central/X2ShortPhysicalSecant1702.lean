import X2QuarticNativeCompensation0245

namespace RectangularH3.X2
open Matrix G29OneTarget
open scoped BigOperators

/-- Actual short-branch §8.50 version of (54). Both outgoing velocities
live in the same first factor, including the η⁻¹ secondary velocity.
At a basic diagonal, the first arm is used with zero derivative; the
literal quotient in (69) has exactly this diagonal convention. The
original next-owner arms cancel the head with the original kernel
coefficients. η scaling is only applied to the whole compensated column. -/
theorem short_physical_secant1702
    {a b c r : ℕ} {B E N : Type*} [Fintype B] [Fintype N]
    (x : Fin r→Fin a→ℂ) (y : Fin r→Fin b→ℂ) (z : Fin r→Fin c→ℂ)
    (p : B⊕E→Fin r) (pn : N→Fin r)
    (s va : B⊕E→ℂ) (base head dirA dirB : Fin a→ℂ) (tilt : N→Fin a→ℂ)
    (η θ δ : ℂ) (hδ : δ ≠ 0) (hθ : θ ≠ 0)
    (hs : Function.Injective s)
    (h : B⊕E) (w : B→ℂ) (v : N→ℂ)
    (hCancel : ∀ l, (∑ j, w j * y (p (.inl j)) l) + (∑ j, v j * y (pn j) l) = 0)
    (hx : ∀ j i, x (p j) i = base i + δ *
      (s j * head i + θ * (va j * dirA i + Sum.elim (fun _ : B => 0) (fun _ : E => η⁻¹) j * dirB i)))
    (hxN : ∀ j i, x (pn j) i = head i + δ * tilt j i) :
    let vel := fun j i => va j * dirA i + Sum.elim (fun _ : B => 0) (fun _ : E => η⁻¹) j * dirB i
    let C := (∑ j, w j • pureCyclic2258 (fun i => (vel (.inl j) i-vel h i)/(s (.inl j)-s h))
          (y (p (.inl j))) (z (p h))) +
      (δ/θ) • (∑ j, v j • pureCyclic2258 (tilt j) (y (pn j)) (z (p h)))
    C ∈ LinearMap.range (tangentMatrix x y z).mulVecLin ∧
      η • C ∈ LinearMap.range (tangentMatrix x y z).mulVecLin := by
  intro vel C
  classical
  let S := LinearMap.range (tangentMatrix x y z).mulVecLin
  let U j := pureCyclic2258 (fun i => head i + θ * ((vel (.inl j) i-vel h i)/(s (.inl j)-s h)))
    (y (p (.inl j))) (z (p h))
  let V j := pureCyclic2258 (x (pn j)) (y (pn j)) (z (p h))
  have hU (j : B) : U j ∈ S := by
    by_cases hj : (Sum.inl j : B⊕E) = h
    · have he : (fun i => head i + θ * ((vel (.inl j) i-vel h i)/(s (.inl j)-s h))) = head := by
        funext i
        simp [hj]
      dsimp only [U]
      rw [he,hj]
      exact first_arm_mem2258 x y z (p h) _
    · exact native_secant_col_mem2258 x y z (p (.inl j)) (p h) base head
        (vel (.inl j)) (vel h) δ θ (s (.inl j)) (s h) hδ
        (sub_ne_zero.mpr (fun e => hj (hs e))) (hx (.inl j)) (hx h)
  have hV (j : N) : V j ∈ S := third_arm_mem2258 x y z (pn j) (p h)
  have hsum : (∑ j, w j • U j) + (∑ j, v j • V j) ∈ S :=
    S.add_mem (S.sum_mem fun j _ => S.smul_mem (w j) (hU j))
      (S.sum_mem fun j _ => S.smul_mem (v j) (hV j))
  have he : (∑ j, w j • U j) + (∑ j, v j • V j) = θ • C := by
    funext p'
    rcases p' with ⟨i,l,m⟩
    simp only [C,U,V,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,pureCyclic2258,hxN]
    let R (j : B) := (vel (.inl j) i-vel h i)/(s (.inl j)-s h)
    let Y (j : B) := y (p (.inl j)) l
    let YN (j : N) := y (pn j) l
    let Z := z (p h) m
    let hd := head i
    let T (j : N) := tilt j i
    change (∑ j, w j * ((hd + θ * R j) * Y j * Z)) +
        (∑ j, v j * ((hd + δ * T j) * YN j * Z)) =
      θ * ((∑ j, w j * (R j * Y j * Z)) + (δ/θ) * (∑ j, v j * (T j * YN j * Z)))
    have h1 : (∑ j, w j * ((hd + θ * R j) * Y j * Z)) =
        hd * Z * (∑ j, w j * Y j) + θ * (∑ j, w j * (R j * Y j * Z)) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : (∑ j, v j * ((hd + δ * T j) * YN j * Z)) =
        hd * Z * (∑ j, v j * YN j) + δ * (∑ j, v j * (T j * YN j * Z)) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1,h2]
    calc
      _ = hd * Z * ((∑ j, w j * Y j) + (∑ j, v j * YN j)) +
          θ * (∑ j, w j * (R j * Y j * Z)) + δ * (∑ j, v j * (T j * YN j * Z)) := by ring
      _ = _ := by
        rw [show (∑ j, w j * Y j) + (∑ j, v j * YN j) = 0 from hCancel l]
        field_simp [hθ]; ring
  rw [he] at hsum
  have hC := S.smul_mem θ⁻¹ hsum
  rw [smul_smul,inv_mul_cancel₀ hθ,one_smul] at hC
  exact ⟨hC,S.smul_mem η hC⟩

#print axioms short_physical_secant1702
end RectangularH3.X2
