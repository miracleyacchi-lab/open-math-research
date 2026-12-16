import A4ManyLayout

/-!
Each dependent slot now gets its own unused ordinary label. The selected
carry would require row m * floor(n/m) + (m-1), hence lies outside
the row range. The slot permutation is the last cyclic rotation.
-/
namespace RectangularH3.OneSided.Many.Offset
noncomputable section
open Fin.NatCast

variable {m n : ℕ} [NeZero m]
def prev (m : ℕ) [NeZero m] : Fin m ≃ Fin m :=
  Equiv.addLeft ⟨m-1,by have := NeZero.pos m; omega⟩

def reserveIdx (h : m ≤ 2*n) (j : Fin m) : Fin (2*n) :=
  ⟨m*(n/m)+(prev m j).val, by
    have hj := (prev m j).isLt
    by_cases hn : n<m
    · rw [Nat.div_eq_of_lt hn,mul_zero];omega
    · have := Nat.mul_div_le n m;omega⟩

theorem reserve_not_carried (h : m ≤ 2*n) (j : Fin m) (i : Fin n) :
    reserveIdx h j ≠ carry h j i := by
  intro he
  have hr : prev m j = rot i j := by
    rw [←res_carry h j i,←he]
    symm
    apply Fin.ext
    rw [Fin.val_natCast]
    simp only [reserveIdx,Nat.mul_add_mod,Nat.mod_eq_of_lt (prev m j).isLt]
  have hm : m-1 = i.val % m := by
    have ht : (⟨m-1,by have := NeZero.pos m; omega⟩ : Fin m) = (i.val : Fin m) :=
      add_right_cancel (show (_:Fin m) + j = (i.val:Fin m) + j from hr)
    exact congrArg Fin.val ht
  have hb := congrArg Fin.val he
  change m*(n/m)+(prev m j).val=m*(i.val/m)+(rot i j).val at hb
  rw [hr] at hb
  have := Nat.mod_add_div i.val m
  have := Nat.mod_add_div n m
  have := Nat.mod_lt n (NeZero.pos m)
  omega

def pairPack (n : ℕ) : Fin 2 × Fin n ≃ Fin (2*n) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])

def reserve (h : m ≤ 2*n) (j : Fin m) : Lot m n :=
  let r := (pairPack n).symm (reserveIdx h j)
  (.inl r.1,r.2)

theorem reserve_group (h : m ≤ 2*n) (j : Fin m) :
    group (reserve h j) = prev m j := by
  change (((pairPack n ((pairPack n).symm (reserveIdx h j))).val) : Fin m) = prev m j
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [Fin.val_natCast]
  simp only [reserveIdx,Nat.mul_add_mod,Nat.mod_eq_of_lt (prev m j).isLt]

theorem reserve_no_recv (h : m ≤ 2*n) (j : Fin m) (i : Fin n) :
    reserve h j ≠ (.inr j,i) := by simp [reserve]

theorem reserve_no_donor (h : m ≤ 2*n) (j : Fin m) (x : Fin m × Fin n) :
    reserve h j ≠ donor h (.inr j) x := by
  intro he
  simp only [donor] at he
  split at he
  · rename_i hh
    rw [←Sum.inr.inj hh] at he
    apply reserve_not_carried h j x.2
    apply (pairPack n).symm.injective
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext (Sum.inl.inj h₁) h₂
  · simp [reserve] at he

#print axioms reserve_group
#print axioms reserve_no_donor
end
end RectangularH3.OneSided.Many.Offset
