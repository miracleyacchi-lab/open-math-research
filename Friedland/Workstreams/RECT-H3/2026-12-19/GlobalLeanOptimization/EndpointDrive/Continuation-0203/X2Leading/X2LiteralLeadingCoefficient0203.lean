import X2LiteralDonor0134
import X2FullFreeColumnRank0134

namespace RectangularH3.X2
open RectangularH3.X1
open scoped BigOperators

variable {k B E I J : Type*} [Field k]

/-- The diagonal convention in the actual short witness is exactly the
ordinary shear at a basic mark, and zero at a supplementary mark. -/
def primaryShortDiag0203 (w : B → k) (h : B ⊕ E) : k :=
  Sum.elim w (fun _ => 0) h

open scoped Classical in
theorem short_divided_difference_0203
    (D : LiteralDonor0134 k B E I J)
    (hs : Function.Injective D.slope) (hv : D.speed = D.slope)
    (l : B) (h : B ⊕ E) :
    (D.speed (.inl l)-D.speed h)/(D.slope (.inl l)-D.slope h) =
      if Sum.inl l = h then 0 else 1 := by
  by_cases he : Sum.inl l = h
  · subst h
    simp
  · rw [hv,if_neg he, div_self (sub_ne_zero.mpr (fun he' => he (hs he')))]

variable [Fintype B]

open scoped Classical in
theorem short_weighted_sum_shear_0203
    {M : Type*} [AddCommGroup M] [Module k M]
    (w : B → k) (v : (B ⊕ E) → M) (h : B ⊕ E) :
    (∑ l : B, (if Sum.inl l = h then (0:k) else w l) • v (.inl l)) =
      (∑ l : B, w l • v (.inl l)) - primaryShortDiag0203 w h • v h := by
  cases h with
  | inl b =>
    have hErase : ∀ l ∈ (Finset.univ : Finset B).erase b,
        (if Sum.inl l = (Sum.inl b : B ⊕ E) then (0:k) else w l) • v (.inl l) =
          w l • v (.inl l) := by
      intro l hl
      simp [Finset.ne_of_mem_erase hl]
    let a : B → M := fun l => (if Sum.inl l = (Sum.inl b : B ⊕ E) then (0:k) else w l) • v (.inl l)
    let c : B → M := fun l => w l • v (.inl l)
    have hae : (∑ l, a l) = ∑ l ∈ (Finset.univ : Finset B).erase b, a l := by
      have h := Finset.sum_erase_add Finset.univ a (Finset.mem_univ b)
      have hb : a b = 0 := by simp [a]
      rw [hb,add_zero] at h
      exact h.symm
    have hce : (∑ l ∈ (Finset.univ : Finset B).erase b, c l) =
        (∑ l, c l) - c b := by
      have h := Finset.sum_erase_add Finset.univ c (Finset.mem_univ b)
      rw [← h,add_sub_cancel_right]
    change (∑ l, a l) = (∑ l, c l) - c b
    exact hae.trans ((Finset.sum_congr rfl hErase).trans hce)
  | inr e => simp [primaryShortDiag0203]

/-- Interpret the original (69) derivative, not an invented matrix, at the
simultaneous v=s specialization. The full original Y and z are retained. -/
theorem primary_difference_eq_free_shear_0203
    (D : LiteralDonor0134 k B E I J) (hs : Function.Injective D.slope)
    (hv : D.speed = D.slope) (h : B ⊕ E) (w : B → k) :
    primaryDifference0134 D h w =
      freeThirdColumn0134
        ((∑ l : B, w l • D.y (.inl l)) - primaryShortDiag0203 w h • D.y h)
        (D.z h) := by
  classical
  funext u
  simp only [primaryDifference0134,freeThirdColumn_apply0134]
  congr 1
  simp only [short_divided_difference_0203 D hs hv,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul]
  have he := short_weighted_sum_shear_0203 w (fun h => D.y h u.1) h
  change (∑ l : B, (if Sum.inl l = h then (0:k) else w l) * D.y (.inl l) u.1) =
    (∑ l : B, w l * D.y (.inl l) u.1) - primaryShortDiag0203 w h * D.y h u.1 at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro l _
  split_ifs <;> simp

end RectangularH3.X2
#print axioms RectangularH3.X2.short_weighted_sum_shear_0203
#print axioms RectangularH3.X2.primary_difference_eq_free_shear_0203
