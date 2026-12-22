import X2LiteralDonor0134
import X2OrderedRectangularLift0945

namespace RectangularH3.X2
open MvPolynomial

variable {K B E I J : Type*} [Field K] [Fintype B] [DecidableEq B] [DecidableEq E]

/-- The actual A contribution on the short-branch original labels.
Unlike a full-slope-injectivity lemma, this applies at the intended
collision: no condition between two unused extra labels is required.
Only an original basic other than the evaluated mark contributes a
denominator. The first-arm diagonal is literally zero in this column. -/
theorem short_primary_physical_read1741
    (D : LiteralDonor0134 K B E I J) (shift : B⊕E → K)
    (h : B⊕E) (w : B→K)
    (ha : ∀ l : B, (.inl l : B⊕E) ≠ h → D.slope (.inl l) ≠ D.slope h) :
    let ν (x : Fin 3→K) (l : B⊕E) := D.slope l + x 0 * shift l
    let q (l : B) : MvPolynomial (Fin 3) K :=
      if (.inl l : B⊕E) = h then 1 else
        C (D.slope (.inl l)-D.slope h) + X 0 * C (shift (.inl l)-shift h)
    let d := ∏ l, q l
    let M : I×J → MvPolynomial (Fin 3) K := fun i =>
      (∑ l, C (w l * (D.speed (.inl l)-D.speed h) * D.y (.inl l) i.1) *
        ∏ m ∈ Finset.univ.erase l, q m) * C (D.z h i.2)
    eval 0 d ≠ 0 ∧
      (∀ i, eval 0 (M i) = eval 0 d * primaryDifference0134 D h w i) ∧
      ∀ (x : Fin 3→K), eval x d ≠ 0 → ∀ i,
        eval x (M i) = eval x d * primaryDifference0134 {D with slope := ν x} h w i := by
  intro ν q d M
  have hq (x : Fin 3→K) (l : B) :
      eval x (q l) = if (.inl l : B⊕E) = h then 1 else ν x (.inl l) - ν x h := by
    by_cases hl : (.inl l : B⊕E) = h
    · simp [q,hl]
    · simp only [q,if_neg hl,map_add,map_mul,eval_C,eval_X,ν]
      ring
  have hd : eval 0 d ≠ 0 := by
    change eval 0 (∏ l,q l) ≠ 0
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    rw [hq]
    split_ifs with he
    · exact one_ne_zero
    · simpa only [ν,Pi.zero_apply,zero_mul,add_zero] using sub_ne_zero.mpr (ha l he)
  have hRead (x : Fin 3→K) (hx : eval x d ≠ 0) (i : I×J) :
      eval x (M i) = eval x d * primaryDifference0134 {D with slope := ν x} h w i := by
    have hh (l : B) : eval x (q l) * (∏ m ∈ Finset.univ.erase l,eval x (q m)) = eval x d := by
      change _ = eval x (∏ m,q m)
      rw [map_prod]
      exact Finset.mul_prod_erase Finset.univ (fun m => eval x (q m)) (Finset.mem_univ l)
    have hn (l : B) : eval x (q l) ≠ 0 := fun h₀ => hx (by rw [← hh l,h₀,zero_mul])
    have he (l : B) : (∏ m ∈ Finset.univ.erase l,eval x (q m)) =
        eval x d * (eval x (q l))⁻¹ := by
      rw [←hh l]
      field_simp [hn l]
    have hsum : (∑ l, (w l * (D.speed (.inl l)-D.speed h) * D.y (.inl l) i.1) *
        (∏ m ∈ Finset.univ.erase l,eval x (q m))) = eval x d * ∑ l, w l *
          ((D.speed (.inl l)-D.speed h)/(ν x (.inl l)-ν x h)) * D.y (.inl l) i.1 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [he,hq]
      by_cases hl : (.inl l : B⊕E) = h
      · simp [hl]
      · rw [if_neg hl,div_eq_mul_inv]
        ring
    simp only [M,map_mul,map_sum,eval_C,map_prod,primaryDifference0134,hsum]
    ring
  refine ⟨hd,?_,hRead⟩
  intro i
  simpa only [ν,Pi.zero_apply,zero_mul,add_zero,primaryDifference0134] using hRead 0 hd i

#print axioms short_primary_physical_read1741
end RectangularH3.X2
