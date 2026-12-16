import ArcPaint27

namespace RectangularH3.OneSided.Many.Fan.Uniform.Arc
noncomputable section
set_option linter.unusedSectionVars false
open Fin.NatCast
variable {m d s u n : ℕ} [NeZero m]

private theorem fit (h : m≤2*n) (a : Fin m) : m*(n/m)+a.val<2*n := by
  by_cases hn : n<m
  · rw [Nat.div_eq_of_lt hn,mul_zero];omega
  have := Nat.mul_div_le n m
  omega

private theorem fit_more (C : Plan m d s u) (n : ℕ) (j : Fin d) (x : Fin s)
    (hx : ¬ x.val < cut m s n) :
    m*(n/m+1)+(paint C n j x).val < 2*n := by
  have e : (paint C n j x).val < m - d*cut m s n := by
    rw [paint,dif_neg hx]
    exact right_lt C n j x hx
  have ht : cut m s n = m-n%m := by unfold cut at *;omega
  have ed := Nat.mul_le_mul_right (cut m s n) C.pure
  have ec := cut_bound C n
  have em := Nat.mod_add_div n m
  have en := Nat.mod_lt n (NeZero.pos m)
  rw [mul_add,mul_one]
  omega

def seat (C : Plan m d s u) (h : m≤2*n) (j : Fin d) (x : Fin s) : Fin (2*n) :=
  if hx : x.val < cut m s n then ⟨_,fit h (paint C n j x)⟩
  else ⟨_,fit_more C n j x hx⟩

theorem seat_color (C : Plan m d s u) (h : m≤2*n) (j : Fin d) (x : Fin s) :
    ((seat C h j x).val : Fin m) = paint C n j x := by
  apply Fin.ext
  rw [Fin.val_natCast]
  unfold seat
  split <;> simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (paint C n j x).isLt]

theorem avoid_last (C : Plan m d s u) (j : Fin d) (x : Fin s) (i : Fin n)
    (hx : x.val < cut m s n) (hr : rot i (anchor C n j)=paint C n j x) :
    i.val%m = m-1-x.val := by
  have hl := left_lt C n j x hx
  have hh := base_lt C n j
  have he : (i.val : Fin m) = paint C n j x + ((cut m s n*j.val:ℕ) : Fin m) := by
    rw [←hr]
    change (i.val : Fin m) = (i.val : Fin m) + -((cut m s n*j.val:ℕ) : Fin m) + _
    rw [add_assoc,neg_add_cancel,add_zero]
  have hv := congrArg Fin.val he
  rw [Fin.val_add,Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt hh,paint,dif_pos hx] at hv
  change i.val%m=(m-1-(cut m s n*j.val+x.val)+cut m s n*j.val)%m at hv
  rw [Nat.mod_eq_of_lt (by omega : m-1-(cut m s n*j.val+x.val)+cut m s n*j.val<m)] at hv
  omega

theorem no_carry (C : Plan m d s u) (h : m≤2*n) (j : Fin d) (x : Fin s) (i : Fin n) :
    seat C h j x ≠ carry h (anchor C n j) i := by
  intro e
  have ht : rot i (anchor C n j) = paint C n j x := by
    rw [←res_carry h,←e,seat_color]
  have hv := congrArg Fin.val e
  unfold seat carry at hv
  split at hv
  · rename_i hx
    have hh := avoid_last C j x i hx ht
    change m*(n/m)+(paint C n j x).val = m*(i.val/m)+(rot i (anchor C n j)).val at hv
    rw [ht] at hv
    have hq := Nat.add_right_cancel hv
    have := Nat.mod_add_div i.val m
    have := Nat.mod_add_div n m
    have := Nat.mod_lt n (NeZero.pos m)
    unfold cut at hx;omega
  · change m*(n/m+1)+(paint C n j x).val = m*(i.val/m)+(rot i (anchor C n j)).val at hv
    rw [ht] at hv
    have := Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (Nat.add_right_cancel hv)
    have hi : i.val/m ≤ n/m := Nat.div_le_div_right i.isLt.le
    omega

def row (C : Plan m d s u) (h : m≤2*n) (j : Fin d) (x : Fin s) : Lot m n :=
  let r := (Offset.pairPack n).symm (seat C h j x)
  (.inl r.1,r.2)

theorem row_color (C : Plan m d s u) (h : m≤2*n) (j : Fin d) (x : Fin s) :
    group (row C h j x) = paint C n j x := by
  change (((Offset.pairPack n ((Offset.pairPack n).symm (seat C h j x))).val) : Fin m) = _
  rw [Equiv.apply_symm_apply,seat_color]

theorem row_safe (C : Plan m d s u) (h : m≤2*n) (j : Fin d) (x : Fin s)
    (r : Fin m × Fin n) : row C h j x ≠ donor h (.inr (anchor C n j)) r := by
  intro he
  simp only [donor] at he
  split at he
  · rename_i hh
    rw [←Sum.inr.inj hh] at he
    apply no_carry C h j x r.2
    apply (Offset.pairPack n).symm.injective
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst he)) (congrArg (fun x : Lot m n => x.2) he)
  · simp [row] at he

#print axioms no_carry
#print axioms row_color
#print axioms row_safe
end
end RectangularH3.OneSided.Many.Fan.Uniform.Arc
