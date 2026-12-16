import A4ManyFrame
import A4ManyCarry

namespace RectangularH3.OneSided.Many
noncomputable section
open Fin.NatCast
variable {m n : ℕ} [NeZero m]

abbrev Lot (m n : ℕ) := Bucket m × Fin n
private def pack (n : ℕ) : Fin 2 × Fin n ≃ Fin (2*n) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])

def group : Lot m n → Fin m
  | (.inl u,i) => ((pack n (u,i)).val : Fin m)
  | (.inr j,i) => rot i j

def spare (h : m ≤ 2*n) (j : Fin m) (i : Fin n) : Lot m n :=
  let r := (pack n).symm (carry h j i)
  (.inl r.1,r.2)

theorem spare_group (h : m ≤ 2*n) (j : Fin m) (i : Fin n) :
    group (spare h j i) = rot i j := by
  simp only [spare,group,Prod.mk.eta,Equiv.apply_symm_apply,res_carry]

theorem spare_injective (h : m ≤ 2*n) (j : Fin m) : Function.Injective (spare h j) := by
  intro i l he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  apply carry_injective h j
  apply (pack n).symm.injective
  exact Prod.ext (Sum.inl.inj h₁) h₂

def donor (h : m ≤ 2*n) (k : Bucket m) (r : Fin m × Fin n) : Lot m n :=
  let j := (rot r.2).symm r.1
  if k = .inr j then spare h j r.2 else (.inr j,r.2)

theorem donor_group (h : m ≤ 2*n) (k : Bucket m) (r : Fin m × Fin n) :
    group (donor h k r) = r.1 := by
  simp only [donor]
  split
  · rw [spare_group,Equiv.apply_symm_apply]
  · simp [group]

theorem donor_ne (h : m ≤ 2*n) (k : Bucket m) (r : Fin m × Fin n) (i : Fin n) :
    donor h k r ≠ (k,i) := by
  simp only [donor]
  split
  · rename_i he; rw [he]; simp [spare]
  · rename_i he; exact fun hh => he (congrArg Prod.fst hh).symm

theorem donor_injective (h : m ≤ 2*n) (k : Bucket m) :
    Function.Injective (donor h k) := by
  intro r t he
  have h₁ : r.1 = t.1 := by rw [← donor_group h k r, ← donor_group h k t,he]
  apply Prod.ext h₁
  simp only [donor] at he
  split at he <;> split at he
  · rename_i hr ht
    have hj := Sum.inr.inj (hr.symm.trans ht)
    rw [hj] at he
    exact spare_injective h _ he
  · simp [spare] at he
  · simp [spare] at he
  · exact congrArg (fun p : Lot m n => p.2) he

#print axioms donor_group
#print axioms donor_ne
#print axioms donor_injective
end
end RectangularH3.OneSided.Many
