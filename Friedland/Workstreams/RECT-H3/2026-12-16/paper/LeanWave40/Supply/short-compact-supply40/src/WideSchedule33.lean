import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Lean.Elab.Tactic.Omega

/-! A cyclic window selects b visible nodes from b+m. Every node
is visible to sufficiently many *distinct* genuine Y labels. -/
namespace RectangularH3.Wide29.Poles
variable {b m c y : ℕ}

abbrev Nodes (b m : ℕ) := Fin b ⊕ Fin m

def window (m : ℕ) (hb : 0<b) (u : ℕ) : Nodes b m ≃ Nodes b m :=
  letI : NeZero (b+m) := ⟨by omega⟩
  let t : Fin (b+m) := ⟨b*u%(b+m),Nat.mod_lt _ (by omega)⟩
  finSumFinEquiv.trans ((Equiv.addLeft t).trans finSumFinEquiv.symm)

theorem window_index (m : ℕ) (hb : 0<b) (u : ℕ) (j : Fin b) :
    (finSumFinEquiv (window m hb u (.inl j))).val=(b*u+j.val)%(b+m) := by
  simp [window,Fin.val_add,Nat.mod_add_mod]

theorem schedule (hb : 0<b) (hy : (b+m)*c≤b*y) (i : Nodes b m) :
    ∃ L : Fin c ↪ Fin y, ∀ k, ∃ j, window m hb (L k).val (.inl j)=i := by
  let N := b+m
  let r := (finSumFinEquiv i).val
  have hr : r<N := (finSumFinEquiv i).isLt
  let T (k : Fin c) := N*k.val+r
  have bound (k : Fin c) : T k < b*y := by
    calc
      _ < N*k.val+N := Nat.add_lt_add_left hr _
      _ = N*(k.val+1) := (Nat.mul_succ ..).symm
      _ ≤ _ := (Nat.mul_le_mul_left N k.isLt).trans hy
  let L (k : Fin c) : Fin y :=
    ⟨T k/b,(Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm];exact bound k)⟩
  let J (k : Fin c) : Fin b := ⟨T k%b,Nat.mod_lt _ hb⟩
  have pos (k : Fin c) : b*(L k).val+(J k).val=T k := Nat.div_add_mod _ _
  have slot (k : Fin c) : window m hb (L k).val (.inl (J k))=i := by
    apply finSumFinEquiv.injective
    apply Fin.ext
    rw [window_index,pos]
    change (N*k.val+r)%N=r
    rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr]
  have inj : Function.Injective L := by
    intro u v h
    have hs := slot u
    rw [h] at hs
    have hj := Sum.inl.inj ((window m hb (L v).val).injective (hs.trans (slot v).symm))
    have ht := pos u
    rw [h,hj,pos] at ht
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (show 0<N by omega)
      (Nat.add_right_cancel (show N*u.val+r=N*v.val+r from ht.symm)))
  exact ⟨⟨L,inj⟩,fun k => ⟨J k,slot k⟩⟩

#print axioms schedule
end RectangularH3.Wide29.Poles
