import PencilCauchy
import Mathlib.Tactic.FieldSimp

/-! An independently useful exact augmented Cauchy test. The constant
row becomes the evaluation at zero after reciprocal reparametrization. -/

namespace RectangularH3.Packing

theorem cauchyPlus_kernel {I J : Type*} [Fintype I] [Fintype J]
    (u : I → ℂ) (v : J → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (hnu : ∀ i, u i ≠ 0) (hnv : ∀ j, v j ≠ 0) (hD : ∀ i j, u i ≠ v j)
    (hc : Fintype.card I ≤ Fintype.card J+1)
    (w : I → ℂ) (hs : ∑ i, w i = 0) (hz : ∀ j, ∑ i, w i / (u i-v j) = 0) :
    ∀ i, w i = 0 := by
  classical
  let U (i : I) := (u i)⁻¹
  let V (j : Option J) : ℂ := j.elim 0 (fun j => -(v j)⁻¹)
  have hU : Function.Injective U := fun _ _ h => hu (inv_injective h)
  have hV : Function.Injective V := by
    rintro (i|i) (j|j) h
    · rfl
    · exfalso; exact (inv_ne_zero (hnv j)) (neg_eq_zero.mp h.symm)
    · exfalso; exact (inv_ne_zero (hnv i)) (neg_eq_zero.mp h)
    · exact congrArg some (hv (inv_injective (neg_injective h)))
  have hn (i : I) (j : Option J) : V j+U i ≠ 0 := by
    cases j with
    | none =>
      simpa only [V,Option.elim,zero_add,U] using inv_ne_zero (hnu i)
    | some j =>
      intro hh
      have h : (u i)⁻¹ = (v j)⁻¹ := by
        change -(v j)⁻¹+(u i)⁻¹ = 0 at hh
        rw [add_comm, ← sub_eq_add_neg] at hh
        exact sub_eq_zero.mp hh
      exact hD i j (inv_injective h)
  have ht (j : Option J) : ∑ i, (U i*w i)/(V j+U i) = 0 := by
    cases j with
    | none =>
      simp only [V,Option.elim,zero_add]
      have hR (i : I) : (U i*w i)/(U i) = w i := by
        rw [mul_comm,mul_div_cancel_right₀ _ (inv_ne_zero (hnu i))]
      simpa only [hR] using hs
    | some j =>
      have hh (i : I) : (U i*w i)/(V (some j)+U i) = -v j*(w i/(u i-v j)) := by
        change ((u i)⁻¹*w i)/(-(v j)⁻¹+(u i)⁻¹) = _
        have he : -(v j)⁻¹+(u i)⁻¹ = (v j-u i)/(u i*v j) := by
          field_simp [hnu i,hnv j]
          ring
        rw [he]
        have hvu : v j-u i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hD i j))
        field_simp [hnu i,hnv j,hvu,sub_ne_zero.mpr (hD i j)]
        ring
      simp only [hh,← Finset.mul_sum,hz,mul_zero]
  intro i
  have hh := cauchy_kernel U V hU hV hn (by simpa using hc) (fun i => U i*w i) ht i
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (hnu i))

#print axioms cauchyPlus_kernel
end RectangularH3.Packing
