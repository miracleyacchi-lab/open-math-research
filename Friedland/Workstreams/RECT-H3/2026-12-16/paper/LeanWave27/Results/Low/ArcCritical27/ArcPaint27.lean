import FanRouting26
import Mathlib.Logic.Equiv.Fintype

/-! The remnant of the last incomplete turn need not have size one.
Allocate one disjoint arc per pure bucket and use a fresh part of
the next turn for any excess. -/
namespace RectangularH3.OneSided.Many.Fan.Uniform.Arc
noncomputable section
set_option linter.unusedSectionVars false
open Fin.NatCast
variable {m d s u n : ℕ} [NeZero m]

def cut (m s n : ℕ) := min s (m-n%m)

theorem cut_pos (C : Plan m d s u) (n : ℕ) : 0<cut m s n := by
  have := C.pairs
  have := Nat.mod_lt n (NeZero.pos m)
  unfold cut; omega

theorem cut_le (m s n : ℕ) : cut m s n ≤ s := min_le_left _ _

theorem cut_bound (C : Plan m d s u) (n : ℕ) : d*cut m s n ≤ m :=
  (Nat.mul_le_mul_left _ (cut_le m s n)).trans C.ownerBound

theorem base_lt (C : Plan m d s u) (n : ℕ) (j : Fin d) :
    cut m s n * j.val < m := by
  have e := Nat.mul_lt_mul_of_pos_left j.isLt (cut_pos C n)
  rw [mul_comm _ d] at e
  exact e.trans_le (cut_bound C n)

def anchor (_C : Plan m d s u) (n : ℕ) (j : Fin d) : Fin m :=
  -((cut m s n * j.val : ℕ) : Fin m)

theorem anchor_inj (C : Plan m d s u) (n : ℕ) :
    Function.Injective (anchor C n) := by
  intro i j e
  have ee := congrArg Fin.val (neg_injective e)
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (base_lt C n i),
    Nat.mod_eq_of_lt (base_lt C n j)] at ee
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (cut_pos C n) ee)

omit [NeZero m] in
private theorem coord_unique {q a b x y : ℕ} (ha : a<q) (hb : b<q)
    (he : q*x+a=q*y+b) : x=y ∧ a=b := by
  have h := congrArg (· % q) he
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
  subst b
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0<q) (Nat.add_right_cancel he),rfl⟩

theorem left_lt (C : Plan m d s u) (n : ℕ) (j : Fin d) (x : Fin s)
    (hx : x.val < cut m s n) :
    cut m s n * j.val + x.val < m :=
  (coord_bound j.isLt hx).trans_le ((mul_comm _ d).le.trans (cut_bound C n))

theorem right_lt (C : Plan m d s u) (n : ℕ) (j : Fin d) (x : Fin s)
    (hx : ¬ x.val < cut m s n) :
    d*(x.val-cut m s n)+j.val < m - d*cut m s n := by
  have e := coord_bound (show x.val-cut m s n < s - cut m s n by omega) j.isLt
  rw [Nat.mul_sub d s] at e
  have := C.ownerBound
  omega

def paint (C : Plan m d s u) (n : ℕ) (j : Fin d) (x : Fin s) : Fin m :=
  if hx : x.val < cut m s n then
    ⟨m-1-(cut m s n*j.val+x.val),by have := NeZero.pos m; omega⟩
  else ⟨d*(x.val-cut m s n)+j.val,lt_of_lt_of_le (right_lt C n j x hx) (Nat.sub_le _ _)⟩

theorem paint_inj (C : Plan m d s u) (n : ℕ) :
    Function.Injective (fun p : Fin d × Fin s => paint C n p.1 p.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  change paint C n i x = paint C n j y at e
  have he := congrArg Fin.val e
  unfold paint at he
  split at he <;> split at he <;> simp only at he
  · rename_i hx hy
    have := left_lt C n i x hx
    have := left_lt C n j y hy
    obtain ⟨e₁,e₂⟩ := coord_unique hx hy
      (show cut m s n * i.val+x.val=cut m s n*j.val+y.val by omega)
    exact Prod.ext (Fin.ext e₁) (Fin.ext e₂)
  · rename_i hx hy
    have := coord_bound i.isLt hx
    rw [mul_comm _ d] at this
    have := right_lt C n j y hy
    have := cut_bound C n
    omega
  · rename_i hx hy
    have := coord_bound j.isLt hy
    rw [mul_comm _ d] at this
    have := right_lt C n i x hx
    have := cut_bound C n
    omega
  · rename_i hx hy
    obtain ⟨e₁,e₂⟩ := coord_unique i.isLt j.isLt he
    exact Prod.ext (Fin.ext e₂) (Fin.ext (show x.val=y.val by omega))

#print axioms anchor_inj
#print axioms paint_inj
end
end RectangularH3.OneSided.Many.Fan.Uniform.Arc
