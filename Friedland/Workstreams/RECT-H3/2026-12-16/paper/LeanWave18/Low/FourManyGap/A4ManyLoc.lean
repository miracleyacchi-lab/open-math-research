import A4ManyLabels
import A4ManyLayout

namespace RectangularH3.OneSided.Many
noncomputable section
variable {m n : ℕ} [NeZero m] (h : m ≤ 2*n) (k : Bucket m)

def locY (j p : Lot m n) : ℂ :=
  match p.1 with
  | .inl _ => if j = (k,p.2) then 1 else 0
  | .inr d => if j = donor h k (d,p.2) then 1 else 0

open Classical in
def locV (j : Option (Lot m n)) : ℂ :=
  j.elim 0 (fun p => if p ∈ Set.range (donor h k) then 1 else 0)

def locParam : SharedVar (Lot m n) → ℂ :=
  Sum.elim (fun jp => locY h k jp.1 jp.2) (locV h k)

theorem loc_recv (i : Fin n) :
    locY h k (k,i) = pAxis (.inl 0,i) + pAxis (.inl 1,i) := by
  funext ⟨p,j⟩
  cases p with
  | inl u =>
    fin_cases u <;> simp [locY,pAxis,eq_comm]
  | inr d =>
    simp [locY,pAxis,Ne.symm (donor_ne h k (d,j) i)]

theorem loc_donor (d : Fin m) (i : Fin n) :
    locY h k (donor h k (d,i)) = pAxis (.inr d,i) := by
  funext ⟨p,j⟩
  cases p with
  | inl u => simp [locY,pAxis,donor_ne h k (d,i) j]
  | inr e => simp [locY,pAxis,(donor_injective h k).eq_iff,eq_comm]

theorem recv_zero (i : Fin n) :
    locV h k (some (k,i)) = 0 := by
  have hn : (k,i) ∉ Set.range (donor h k) := by
    rintro ⟨r,hr⟩
    exact donor_ne h k r i hr
  exact if_neg hn

theorem donor_one (r : Fin m × Fin n) : locV h k (some (donor h k r)) = 1 :=
  if_pos (show donor h k r ∈ Set.range (donor h k) from ⟨r,rfl⟩)

theorem loc_pair (i : Fin n) (f lam : Lot m n → ℂ) (hl : Function.Injective lam)
    (h₀ : markFirst (mask group (group (k,i)) (locParam h k)) (some (k,i)) f=0)
    (h₁ : markSecond (mask group (group (k,i)) (locParam h k)) lam (some (k,i)) f=0) :
    f (.inl 0,i)=0 ∧ f (.inl 1,i)=0 := by
  have hy : sharedRel (mask group (group (k,i)) (locParam h k)) (some (k,i)) =
      pAxis (.inl 0,i) + pAxis (.inl 1,i) := by
    rw [mask_some,if_pos rfl]
    exact loc_recv h k i
  have hx : f (.inl 0,i) + f (.inl 1,i) = 0 := by
    simpa [markFirst,hy,sharedDot,pAxis,add_mul,ite_mul,Finset.sum_add_distrib] using h₀
  have hz : lam (.inl 0,i) * f (.inl 0,i) + lam (.inl 1,i) * f (.inl 1,i) = 0 := by
    simpa [markSecond,hy,sharedDot,pAxis,mul_add,add_mul,mul_ite,ite_mul,
      Finset.sum_add_distrib] using h₁
  apply pair_kernel _ hx hz
  intro he
  exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (congrArg Prod.fst (hl he)))

#print axioms loc_pair
end
end RectangularH3.OneSided.Many
