import TailPlusData

namespace RectangularH3.OneSided.Many.TailPlus
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m n : ℕ} [NeZero m] {T : Type*} [Fintype T] [DecidableEq T]
  {h : m ≤ 2*n} {k : Bucket m} {g : Wide m n T → Fin m}
  {mark : Labels (Wide m n T) m → Bucket m}
  (C : Route h k g mark)
  (hg : ∀ i, g (.inl i) = group i)

def orig (C : Route h k g mark) (i : Fin n) : Option (Wide m n T) :=
  some (.inl (k,i))

def oldSend (C : Route h k g mark) (d : Fin m) (i : Fin n) : Option (Wide m n T) :=
  some (.inl (donor h k (d,i)))

def newSend (t : T) : Option (Wide m n T) :=
  some (.inr (C.send t))

include hg in
theorem transfer (d : Fin m) (j : Option (Wide m n T))
    (s : Option (Wide m n T) → ℂ) (f : Wide m n T → ℂ)
    (hzero : extendV C j = 0) :
    markThird (mask g d (param C)) s j f =
      (∑ i : Fin n, f (.inl (.inr d,i)) / (s (oldSend C d i) - s j)) +
      ∑ t : T, if C.color t=d then f (.inr (.inr t)) / (s (newSend C t) - s j) else 0 := by
  have hn : extendV C none = 0 := rfl
  unfold markThird
  simp only [voice,hzero,sub_zero]
  rw [Fintype.sum_option,hn,zero_div,zero_mul,zero_add,Fintype.sum_sum_type]
  congr 1
  · symm
    refine Fintype.sum_of_injective _ (donor_inj h k d) _ _ ?_ ?_
    · intro i hi
      by_cases he : group i=d
      · have h' : i ∉ Set.range (donor h k) := by
          rintro ⟨⟨e,v⟩,rfl⟩
          have : e=d := (donor_group h k (e,v)).symm.trans he
          subst e
          exact hi ⟨v,rfl⟩
        have hz : extendV C (some (.inl i))=0 := if_neg h'
        rw [hz,zero_div,zero_mul]
      · rw [rowY,hg,if_neg he]
        simp [sharedDot]
    · intro i
      rw [oldDonorV,rowY,hg,donor_group,if_pos rfl,donorY,dot_axis]
      simp [oldSend,div_eq_mul_inv,mul_comm]
  · symm
    refine Fintype.sum_of_injective _ C.send.injective _ _ ?_ ?_
    · intro q hq
      have hz : extendV C (some (.inr q))=0 := if_neg hq
      rw [hz,zero_div,zero_mul]
    · intro t
      rw [sendV,rowY,C.colors]
      split
      · rw [sendY,dot_axis]
        simp [newSend,div_eq_mul_inv,mul_comm]
      · simp [sharedDot]

#print axioms transfer
end
end RectangularH3.OneSided.Many.TailPlus
