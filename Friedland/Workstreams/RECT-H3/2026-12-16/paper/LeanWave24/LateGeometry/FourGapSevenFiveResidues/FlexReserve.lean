import ManyReserve

namespace RectangularH3.OneSided.Many.TailFlex
open Fin.NatCast
noncomputable section
variable {m n : ℕ} [NeZero m]

/-- Use a completely fresh cyclic block, strictly after both the
carry blocks and the bucket's reserved ordinary owner. -/
def freshIndex (w : 2*m≤n) (d : Fin m) : Fin (2*n) :=
  ⟨m*(n/m+1)+d.val,by
    have hq : 2≤n/m := (Nat.le_div_iff_mul_le (NeZero.pos m)).mpr (by simpa [mul_comm] using w)
    have h₁ : m*(n/m+2) ≤ 2*n := by
      calc
        _ ≤ m*(n/m+n/m) := Nat.mul_le_mul_left _ (by omega)
        _ = m*(n/m)+m*(n/m) := by rw [mul_add]
        _ ≤ _ := by have := Nat.mul_div_le n m; omega
    have ht := d.isLt
    rw [mul_add] at h₁ ⊢
    simp only [mul_one, Nat.mul_succ] at h₁ ⊢
    omega⟩

def fresh (w : 2*m≤n) (d : Fin m) : Lot m n :=
  let r := (Offset.pairPack n).symm (freshIndex w d)
  (.inl r.1,r.2)

theorem fresh_group (w : 2*m≤n) (d : Fin m) : group (fresh w d) = d := by
  change (((Offset.pairPack n ((Offset.pairPack n).symm (freshIndex w d))).val) : Fin m) = d
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [Fin.val_natCast]
  change (m*(n/m+1)+d.val)%m=d.val
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt d.isLt]

omit [NeZero m] in
private theorem oldBlock (i : Fin n) (d : Fin m) :
    m*(i.val/m)+d.val < m*(n/m+1) := by
  have hb : i.val/m ≤ n/m := Nat.div_le_div_right i.isLt.le
  have hd := d.isLt
  have ht := Nat.mul_le_mul_left m hb
  rw [mul_add,mul_one]
  omega

theorem fresh_no_donor (w : 2*m≤n) (h : m≤2*n) (k : Bucket m) (d : Fin m)
    (r : Fin m × Fin n) : fresh w d ≠ donor h k r := by
  intro he
  simp only [donor] at he
  split at he
  · rename_i hh
    have hi : freshIndex w d = carry h ((rot r.2).symm r.1) r.2 := by
      apply (Offset.pairPack n).symm.injective
      exact Prod.ext (Sum.inl.inj (congrArg Prod.fst he)) (congrArg (fun x : Lot m n => x.2) he)
    have hv := congrArg Fin.val hi
    change m*(n/m+1)+d.val=m*(r.2.val/m)+(rot r.2 ((rot r.2).symm r.1)).val at hv
    have hlt := oldBlock r.2 (rot r.2 ((rot r.2).symm r.1))
    omega
  · simp [fresh] at he

theorem fresh_no_recv (w : 2*m≤n) (d k : Fin m) (i : Fin n) :
    fresh w d ≠ (.inr k,i) := by simp [fresh]

theorem fresh_no_owner (w : 2*m≤n) (h : m≤2*n) (d k : Fin m) :
    fresh w d ≠ Offset.reserve h k := by
  intro he
  have hi : freshIndex w d = Offset.reserveIdx h k := by
    apply (Offset.pairPack n).symm.injective
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst he)) (congrArg (fun x : Lot m n => x.2) he)
  have hv := congrArg Fin.val hi
  change m*(n/m+1)+d.val=m*(n/m)+(Offset.prev m k).val at hv
  have hk := (Offset.prev m k).isLt
  rw [mul_add,mul_one] at hv
  omega

#print axioms fresh_group
#print axioms fresh_no_donor
#print axioms fresh_no_owner
end
end RectangularH3.OneSided.Many.TailFlex
