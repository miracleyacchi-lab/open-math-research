import TailFlexData

namespace RectangularH3.OneSided.Many.TailFlex
open scoped BigOperators
open TailPlus (Tail Wide)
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
  some (coreDonor C (d,i))

def newSend (t : T) : Option (Wide m n T) := some (C.send t)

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
  rw [Fintype.sum_option,hn,zero_div,zero_mul,zero_add]
  have hmain :
      ∑ x : Wide m n T, extendV C (some x) / (s (some x) - s j) *
          sharedDot (sharedRel (mask g d (param C)) (some x)) f =
      ∑ u : (Fin m × Fin n) ⊕ T, extendV C (some (rows C u)) /
          (s (some (rows C u)) - s j) *
          sharedDot (sharedRel (mask g d (param C)) (some (rows C u))) f := by
    symm
    refine Fintype.sum_of_injective _ (rows C).injective _ _ ?_ (fun _ => rfl)
    intro x hx
    have hz : extendV C (some x)=0 := if_neg hx
    rw [hz,zero_div,zero_mul]
  rw [hmain,Fintype.sum_sum_type]
  congr 1
  · symm
    refine Fintype.sum_of_injective (fun i : Fin n => (d,i)) (fun _ _ e => (Prod.mk.inj e).2) _ _ ?_ ?_
    · rintro ⟨a,i⟩ hi
      have he : a≠d := fun e => hi ⟨i,Prod.ext e.symm rfl⟩
      change extendV C (some (coreDonor C (a,i))) / _ *
         sharedDot (sharedRel (mask g d (param C)) (some (coreDonor C (a,i)))) f=0
      rw [rowY,coreDonor,hg,donor_group,if_neg he]
      simp [sharedDot]
    · intro i
      change f (.inl (.inr d,i)) / _ =
        extendV C (some (coreDonor C (d,i))) / _ *
          sharedDot (sharedRel (mask g d (param C)) (some (coreDonor C (d,i)))) f
      rw [oldDonorV,rowY,show g (coreDonor C (d,i)) = d from (hg _).trans (donor_group h k (d,i)),if_pos rfl,donorY,dot_axis]
      change f (.inl (.inr d,i)) / (s (oldSend C d i)-s j) =
        1 / (s (oldSend C d i)-s j) * f (.inl (.inr d,i))
      rw [div_eq_mul_inv,one_div,mul_comm]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    change extendV C (some (C.send t)) / _ *
      sharedDot (sharedRel (mask g d (param C)) (some (C.send t))) f = _
    rw [sendV,rowY,C.colors]
    split
    · rw [sendY,dot_axis]
      change 1 / (s (newSend C t)-s j) * f (.inr (.inr t)) =
        f (.inr (.inr t)) / (s (newSend C t)-s j)
      rw [one_div,div_eq_mul_inv,mul_comm]
    · simp [sharedDot]

#print axioms transfer
end
end RectangularH3.OneSided.Many.TailFlex
