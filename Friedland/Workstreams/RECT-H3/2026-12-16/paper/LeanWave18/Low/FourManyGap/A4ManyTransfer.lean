import A4ManyLoc
import CenteredCauchy

/-! Each missing coordinate is controlled by the mask of its donor;
the columns of that colour form a Cauchy system. -/
namespace RectangularH3.OneSided.Many
open scoped BigOperators
noncomputable section
variable {m n : ℕ} [NeZero m] (h : m ≤ 2*n) (k : Bucket m)

theorem donor_inj (d : Fin m) :
    Function.Injective (fun j : Fin n => donor h k (d,j)) := by
  intro i j e
  exact (Prod.mk.inj (donor_injective h k e)).2

theorem loc_transfer (d : Fin m) (i : Fin n) (f : Lot m n → ℂ) (s : Option (Lot m n) → ℂ) :
    markThird (mask group d (locParam h k)) s (some (k,i)) f =
      ∑ j : Fin n, f (.inr d,j) / (-s (some (k,i)) + s (some (donor h k (d,j)))) := by
  have hr : sharedV (mask group d (locParam h k)) (some (k,i)) = 0 := recv_zero h k i
  have hn : sharedV (mask group d (locParam h k)) none = 0 := rfl
  unfold markThird
  rw [Fintype.sum_option,hr,hn,sub_self,zero_div,zero_mul,zero_add]
  symm
  refine Fintype.sum_of_injective _ (donor_inj h k d) _ _ ?_ ?_
  · intro p hp
    by_cases hg : group p = d
    · have hp' : p ∉ Set.range (donor h k) := by
        rintro ⟨⟨e,j⟩,rfl⟩
        have hd : e = d := (donor_group h k (e,j)).symm.trans hg
        subst e
        exact hp ⟨j,rfl⟩
      have h0 : sharedV (mask group d (locParam h k)) (some p) = 0 := if_neg hp'
      rw [h0,sub_self,zero_div,zero_mul]
    · rw [mask_some,if_neg hg]
      simp [sharedDot]
  · intro j
    have ha : sharedRel (mask group d (locParam h k)) (some (donor h k (d,j))) =
        pAxis (.inr d,j) := by
      rw [mask_some,if_pos (donor_group h k (d,j))]
      exact loc_donor h k d j
    have hv : sharedV (mask group d (locParam h k)) (some (donor h k (d,j))) = 1 :=
      donor_one h k (d,j)
    rw [ha,hv,sub_zero]
    simp [sharedDot,pAxis,div_eq_mul_inv,sub_eq_add_neg,mul_comm,add_comm]

theorem receiver (s : Option (Lot m n) → ℂ) (hs : Function.Injective s)
    (lam : Lot m n → ℂ) (hl : Function.Injective lam) :
    Blocks group (fun i : Fin n => some (k,i)) s lam (locParam h k) := by
  intro f h₀ h₁ h₂
  have hp (i : Fin n) := loc_pair h k i f lam hl (h₀ (group (k,i)) i) (h₁ (group (k,i)) i)
  have hq (d : Fin m) : ∀ j : Fin n, f (.inr d,j) = 0 := by
    refine Packing.cauchy_kernel (fun j : Fin n => s (some (donor h k (d,j))))
      (fun i : Fin n => -s (some (k,i))) ?_ ?_ ?_ le_rfl (fun j => f (.inr d,j)) ?_
    · intro i j e
      exact donor_inj h k d (Option.some.inj (hs e))
    · intro i j e
      exact (Prod.mk.inj (Option.some.inj (hs (neg_injective e)))).2
    · intro i j
      rw [add_comm,← sub_eq_add_neg]
      exact sub_ne_zero.mpr (fun e => donor_ne h k _ _ (Option.some.inj (hs e)))
    · intro i
      exact (loc_transfer h k d i f s).symm.trans (h₂ d i)
  funext ⟨e,j⟩
  cases e with
  | inl d =>
    fin_cases d
    · exact (hp j).1
    · exact (hp j).2
  | inr d => exact hq d j

include h in
theorem receiver_open (s : Option (Lot m n) → ℂ) (hs : Function.Injective s)
    (lam : Lot m n → ℂ) (hl : Function.Injective lam) :
    Contact.Generic (Blocks group (fun i : Fin n => some (k,i)) s lam) := by
  exact multi_open _ _ _ _ ⟨locParam h k, receiver h k s hs lam hl⟩

#print axioms loc_transfer
#print axioms receiver_open
end
end RectangularH3.OneSided.Many
