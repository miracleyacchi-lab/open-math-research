import X2LiteralDonor0134
import X2OrderedRectangularLift0945

namespace RectangularH3.X2
open MvPolynomial

variable {K B E I J : Type*} [Field K] [Fintype B] [DecidableEq B]

/-- The §8.50 secondary block on the actual projected owner marks.
All basic velocities to this receiver are zero, while this extra
label has velocity η⁻¹ and slope anchor + γ shift.  The same original
basic factors and the same extra third vector are used both before and
after η compensation.  Specialize γ=0 only after clearing their
actual, nonvanishing denominators; this yields the literal H₀ column. -/
theorem short_secondary_physical_read1702
    (D : LiteralDonor0134 K B E I J) (anchor shift : K)
    (h : E) (w : B→K) (ha : ∀ l : B, D.slope (.inl l) ≠ anchor) :
    let q (l : B) : MvPolynomial (Fin 3) K :=
      C (D.slope (.inl l)-anchor) - X 1 * C shift
    let d := ∏ l, q l
    let M : I×J → MvPolynomial (Fin 3) K := fun i =>
      -(∑ l, C (w l * D.y (.inl l) i.1) * ∏ m ∈ Finset.univ.erase l, q m) * C (D.z (.inr h) i.2)
    eval 0 d ≠ 0 ∧
      (∀ i, eval 0 (M i) = eval 0 d * secondaryDifference0134 D anchor h w i) ∧
      ∀ (x : Fin 3→K), x 0 ≠ 0 → eval x d ≠ 0 → ∀ i,
        eval x (M i) = eval x d * (x 0 * ((∑ l,
          w l * ((0-(x 0)⁻¹)/(D.slope (.inl l)-(anchor+x 1*shift))) *
            D.y (.inl l) i.1) * D.z (.inr h) i.2)) := by
  intro q d M
  have hq (x : Fin 3→K) (l : B) :
      eval x (q l) = D.slope (.inl l) - (anchor + x 1 * shift) := by
    simp only [q,map_sub,map_mul,eval_C,eval_X]
    ring
  have hd : eval 0 d ≠ 0 := by
    simp only [d,map_prod,hq,Pi.zero_apply,zero_mul,add_zero]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (ha l)
  have hRead (x : Fin 3→K) (hx : eval x d ≠ 0) (i : I×J) :
      eval x (M i) = eval x d * (-(∑ l,
        w l * (D.slope (.inl l)-(anchor+x 1*shift))⁻¹ * D.y (.inl l) i.1) * D.z (.inr h) i.2) := by
    have hh (l : B) : (eval x (q l)) * (∏ m ∈ Finset.univ.erase l,eval x (q m)) = eval x d := by
      change _ = eval x (∏ m, q m)
      rw [map_prod]
      exact Finset.mul_prod_erase Finset.univ (fun m => eval x (q m)) (Finset.mem_univ l)
    have hn (l : B) : eval x (q l) ≠ 0 := fun hz => hx (by rw [←hh l,hz,zero_mul])
    have he (l : B) : (∏ m ∈ Finset.univ.erase l,eval x (q m)) =
        eval x d * (D.slope (.inl l)-(anchor+x 1*shift))⁻¹ := by
      rw [←hq,←hh l]
      field_simp [hn l]
    have hsum : (∑ l, (w l * D.y (.inl l) i.1) *
        (∏ m ∈ Finset.univ.erase l,eval x (q m))) =
        eval x d * ∑ l, w l * (D.slope (.inl l)-(anchor+x 1*shift))⁻¹ * D.y (.inl l) i.1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [he]; ring
    simp only [M,map_mul,map_neg,map_sum,eval_C,map_prod,hsum]
    ring
  refine ⟨hd,?_,?_⟩
  · intro i
    simpa only [Pi.zero_apply,zero_mul,add_zero,secondaryDifference0134,slopeDiagonal0113] using hRead 0 hd i
  · intro x hη hx i
    have hsum : -(∑ l, w l * (D.slope (.inl l)-(anchor+x 1*shift))⁻¹ * D.y (.inl l) i.1) =
        x 0 * ∑ l, w l * ((0-(x 0)⁻¹)/(D.slope (.inl l)-(anchor+x 1*shift))) *
          D.y (.inl l) i.1 := by
      rw [Finset.mul_sum,←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by
        rw [zero_sub,div_eq_mul_inv]
        calc
          -(w l * (D.slope (.inl l)-(anchor+x 1*shift))⁻¹ * D.y (.inl l) i.1) =
            -(w l * (x 0 * (x 0)⁻¹) * (D.slope (.inl l)-(anchor+x 1*shift))⁻¹ * D.y (.inl l) i.1) := by
            rw [mul_inv_cancel₀ hη,mul_one]
          _ = x 0 * (w l * (-(x 0)⁻¹ * (D.slope (.inl l)-(anchor+x 1*shift))⁻¹) * D.y (.inl l) i.1) := by ring
    rw [hRead x hx,hsum,mul_assoc (x 0)]

#print axioms short_secondary_physical_read1702
end RectangularH3.X2
