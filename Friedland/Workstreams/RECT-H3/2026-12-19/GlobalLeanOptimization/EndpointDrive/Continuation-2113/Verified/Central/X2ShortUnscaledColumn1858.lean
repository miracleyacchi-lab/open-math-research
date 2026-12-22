import X2ShortPrimaryPhysicalRead1741

namespace RectangularH3.X2
open MvPolynomial

variable {K B E I J : Type*} [Field K] [Fintype B]

/-- Literal unscaled basic/star-W′ branch of (54). The original basic
and evaluated slopes are fixed along the curve. On the basic label
there is no secondary velocity; on the protected star its projected
D* coefficient is zero. Both cases retain the original A term at zero
without falsely η-scaling it away. -/
theorem short_unscaled_column1858
    (D : LiteralDonor0134 K B E I J) (h : B⊕E) (w : B→K) (a b : K)
    (corr : I×J → MvPolynomial (Fin 3) K)
    (hCorr : ∀ i, eval 0 (corr i)=0)
    (hStar : ∀ e : E,h=.inr e → b ≠ 0 → ∀ i : I,
      ∑ l, w l * (D.slope (.inl l)-D.slope h)⁻¹ * D.y (.inl l) i = 0) :
    let M (i : I×J) := C (a * primaryDifference0134 D h w i) + corr i
    let L (t : Fin 3→K) (i : I×J) :=
      a * primaryDifference0134 D h w i -
        ((Sum.elim (fun _ : B => 0) (fun _ : E => (t 0)⁻¹) h) * b) *
          ((∑ l, w l * (D.slope (.inl l)-D.slope h)⁻¹ * D.y (.inl l) i.1) * D.z h i.2) +
        eval t (corr i)
    (∀ i,eval 0 (M i) = a * primaryDifference0134 D h w i) ∧ ∀ t i,eval t (M i)=L t i := by
  intro M L
  refine ⟨?_,?_⟩
  · intro i
    simp only [M,map_add,eval_C,hCorr,add_zero]
  · intro t i
    have hB : ((Sum.elim (fun _ : B => 0) (fun _ : E => (t 0)⁻¹) h) * b) *
        ((∑ l, w l * (D.slope (.inl l)-D.slope h)⁻¹ * D.y (.inl l) i.1) * D.z h i.2) = 0 := by
      cases h with
      | inl l => simp only [Sum.elim_inl,zero_mul]
      | inr e =>
        by_cases hb : b=0
        · rw [hb,mul_zero,zero_mul]
        · rw [hStar e rfl hb i.1,zero_mul,mul_zero]
    simp only [M,L,map_add,eval_C,hB,sub_zero]

#print axioms short_unscaled_column1858
end RectangularH3.X2
