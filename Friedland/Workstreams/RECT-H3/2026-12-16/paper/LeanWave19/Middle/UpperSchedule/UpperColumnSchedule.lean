import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Section 1, EXCEPTIONAL_COLUMNS: the periodic allocation is an actual
schedule. No probability or genericity is part of these bounds. -/
namespace RectangularH3.Packet.Upper.Columns
open scoped BigOperators

def budgetPrefix (w : ℕ → ℕ) (b : ℕ) : ℕ := ∑ j ∈ Finset.range b, w j

theorem prefix_succ (w : ℕ → ℕ) (b : ℕ) : budgetPrefix w (b+1)=budgetPrefix w b+w b :=
  Finset.sum_range_succ _ _

theorem prefix_locate {w : ℕ → ℕ} {b t : ℕ} (ht : t<budgetPrefix w b) :
    ∃ j : Fin b, ∃ u < w j.val, budgetPrefix w j.val+u=t := by
  induction b with
  | zero => simp [budgetPrefix] at ht
  | succ b ih =>
    rw [prefix_succ] at ht
    by_cases he : t<budgetPrefix w b
    · obtain ⟨j,u,hu,hj⟩ := ih he
      exact ⟨j.castSucc,u,hu,hj⟩
    · exact ⟨Fin.last b,t-budgetPrefix w b,by change t-budgetPrefix w b<w b; omega,by change budgetPrefix w b+(t-budgetPrefix w b)=t; omega⟩

def weight {B k : ℕ} (q : Fin B → ℕ) (j : ℕ) : ℕ :=
  if hj : j<B then min (q ⟨j,hj⟩) k else 0

theorem prefix_total {B k : ℕ} (q : Fin B → ℕ) :
    budgetPrefix (weight (k:=k) q) B = ∑ j, min (q j) k := by
  unfold budgetPrefix
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl (fun j _ => by simp [weight,j.isLt])

def cyclic (k first s : ℕ) : ℕ := (first+s)%k

theorem cyclic_inj {k first s t : ℕ} (hs : s<k) (ht : t<k)
    (he : cyclic k first s=cyclic k first t) : s=t := by
  let u : Fin k := ⟨first%k,Nat.mod_lt _ (by omega)⟩
  let sl : Fin k := ⟨s,hs⟩
  let tl : Fin k := ⟨t,ht⟩
  have hst : u+sl=u+tl := by
    apply Fin.ext
    simpa [cyclic,u,sl,tl,Fin.val_add,Nat.mod_add_mod] using he
  exact congrArg Fin.val (add_left_cancel hst)

def tokenRow {B k : ℕ} (q : Fin B → ℕ) (j : Fin B) (u : ℕ) : ℕ :=
  cyclic k (budgetPrefix (weight (k:=k) q) j.val) u

theorem row_has_columns {B k : ℕ} (q : Fin B → ℕ)
    (hroom : k*k ≤ ∑ j,min (q j) k) (i : Fin k) :
    ∃ J : Fin k ↪ Fin B, ∃ u : Fin k → ℕ,
      ∀ l, u l < min (q (J l)) k ∧ tokenRow (k:=k) q (J l) (u l)=i.val := by
  classical
  have defpos (l : Fin k) : k*l.val+i.val < budgetPrefix (weight (k:=k) q) B := by
    rw [prefix_total]
    apply lt_of_lt_of_le _ hroom
    calc
      k*l.val+i.val < k*l.val+k := Nat.add_lt_add_left i.isLt _
      _ = k*(l.val+1) := (Nat.mul_succ ..).symm
      _ ≤ k*k := Nat.mul_le_mul_left _ (by omega)
  choose j u hu ht using fun (l : Fin k) => prefix_locate (defpos l)
  have hu' (l : Fin k) : u l < min (q (j l)) k := by simpa [weight,(j l).isLt] using hu l
  have hh (l : Fin k) : tokenRow (k:=k) q (j l) (u l)=i.val := by
    unfold tokenRow cyclic
    rw [ht l]
    simp [Nat.mul_comm k l.val,Nat.mod_eq_of_lt i.isLt]
  refine ⟨⟨j,?_⟩,u,fun l => ⟨hu' l,hh l⟩⟩
  intro l l' he
  have huv : u l=u l' := by
    have h := (hh l).trans (hh l').symm
    unfold tokenRow at h
    rw [he] at h
    exact cyclic_inj ((hu' l).trans_le (min_le_right ..))
      ((hu' l').trans_le (min_le_right ..)) h
  have hm := ht l
  rw [he,huv,ht l'] at hm
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (by omega : k*l.val=k*l'.val))

#print axioms row_has_columns
end RectangularH3.Packet.Upper.Columns
