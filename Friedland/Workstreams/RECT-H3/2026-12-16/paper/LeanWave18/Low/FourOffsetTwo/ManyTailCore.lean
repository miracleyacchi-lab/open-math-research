import ManyTailData
import ManySlotsMark

namespace RectangularH3.OneSided.Many.Offset
noncomputable section
variable {m n : ℕ} [NeZero m] (h : m ≤ 2*n) (k : Bucket m)

theorem core_third (d : Fin m) (i : Fin n)
    (f : Wide m n → ℂ) (s : Option (Wide m n) → ℂ) :
    markThird (mask wideGroup d (extParam h k)) s (some (.inl (k,i))) f =
    markThird (mask group d (locParam h k)) (s ∘ keep) (some (k,i)) (f ∘ Sum.inl) := by
  let v := mask wideGroup d (extParam h k)
  let z := mask group d (locParam h k)
  have v0 : sharedV v none = 0 := rfl
  have z0 : sharedV z none = 0 := rfl
  have vx (p : Lot m n) : sharedV v (some (.inl p)) = locV h k (some p) := rfl
  have vy (j : Fin 2) : sharedV v (some (.inr j)) = 0 := rfl
  have zx (p : Lot m n) : sharedV z (some p) = locV h k (some p) := rfl
  change markThird v s (some (.inl (k,i))) f =
    markThird z (s ∘ keep) (some (k,i)) (f ∘ Sum.inl)
  unfold markThird
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_option]
  simp only [v0,z0,vx,vy,zx,recv_zero,sub_zero,zero_div,zero_mul,Finset.sum_const_zero,
    add_zero,zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hr : j ∈ Set.range (donor h k)
  · obtain ⟨r,rfl⟩ := hr
    exact congrArg (fun x => locV h k (some (donor h k r)) /
      (s (some (.inl (donor h k r))) - s (some (.inl (k,i)))) * x)
      (core_first h k d _ (donor_off h k r) f)
  · have hv : locV h k (some j)=0 := if_neg hr
    rw [hv,zero_div,zero_mul,zero_div,zero_mul]

theorem core_zero (s : Option (Wide m n) → ℂ) (hs : Function.Injective s)
    (lam : Wide m n → ℂ) (hl : Function.Injective lam) (f : Wide m n → ℂ)
    (h₀ : ∀ d i, assignment (pick d i)=k → markFirst (mask wideGroup d (extParam h k)) i f=0)
    (h₁ : ∀ d i, assignment (pick d i)=k → markSecond (mask wideGroup d (extParam h k)) lam i f=0)
    (h₂ : ∀ d i, assignment (pick d i)=k → markThird (mask wideGroup d (extParam h k)) s i f=0) :
    f ∘ Sum.inl = 0 := by
  apply receiver h k (s ∘ keep) (hs.comp keep_inj) (lam ∘ Sum.inl)
    (hl.comp (fun _ _ e => Sum.inl.inj e))
  · intro d i
    exact (core_first h k d (k,i) (recv_off h k i) f).symm.trans
      (h₀ d (some (.inl (k,i))) rfl)
  · intro d i
    exact (core_second h k d (k,i) (recv_off h k i) f lam).symm.trans
      (h₁ d (some (.inl (k,i))) rfl)
  · intro d i
    exact (core_third h k d i f s).symm.trans (h₂ d (some (.inl (k,i))) rfl)

#print axioms core_third
#print axioms core_zero
end
end RectangularH3.OneSided.Many.Offset
