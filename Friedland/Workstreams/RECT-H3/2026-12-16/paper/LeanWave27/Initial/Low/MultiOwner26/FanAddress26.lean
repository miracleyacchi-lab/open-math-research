import FanData26
import FlexReserve
import Mathlib.Tactic.Linarith

namespace RectangularH3.OneSided.Many.Fan.Uniform
noncomputable section
set_option linter.unusedSectionVars false
open TailPlus (Wide Tail)

/-- d pure slots, s pairs and u singleton transfers in each pure slot.
Every marked colour is assigned by its remainder modulo d. -/
structure Plan (m d s u : ℕ) : Prop where
  pairs : 1≤s
  pure : 2≤d
  width : 2*s+u+d=m+2
  ownerBound : d*s≤m
  sendBound : d*u≤2*s+u

variable {m d s u n : ℕ} [NeZero m]
abbrev B (s : ℕ) := Fin (s-1)
abbrev T (s u : ℕ) := B s × Fin 2 ⊕ Fin u
abbrev Q (s u : ℕ) := Tail (T s u)
abbrev W (m n s u : ℕ) := Wide m n (T s u)

def colIndex (C : Plan m d s u) : Option (B s) ≃ Fin s :=
  Fintype.equivFinOfCardEq (by simp only [B,Fintype.card_option,Fintype.card_fin]; have := C.pairs;omega)

def addr (C : Plan m d s u) : Q s u ≃ Fin (2*s+u) :=
  Fintype.equivFinOfCardEq (by
    simp only [Q,T,B,Tail,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have := C.pairs;omega)

def tint (C : Plan m d s u) (q : Q s u) : Fin m :=
  ⟨(addr C q).val, by have := (addr C q).isLt; have := C.width;have := C.pure;omega⟩

theorem tint_inj (C : Plan m d s u) : Function.Injective (tint C) :=
  fun _ _ e => (addr C).injective (Fin.ext (congrArg (fun i : Fin m => i.val) e))

def g (C : Plan m d s u) : W m n s u → Fin m := Sum.elim group (tint C)

def ord (C : Plan m d s u) (q : Q s u) : Bucket m :=
  if h : (addr C q).val<2 then .inl ⟨_,h⟩
  else .inr ⟨(addr C q).val-2+d,by have := (addr C q).isLt; have := C.width;omega⟩

def dep (C : Plan m d s u) (x : Fin m) : Bucket m :=
  .inr ⟨x.val % d,by have := C.pure;have := Nat.mod_lt x.val (by omega : 0<d);
                     have := C.pairs; have := C.width;omega⟩

def tag (C : Plan m d s u) : Labels (W m n s u) m → Bucket m :=
  Sum.elim (Sum.elim Prod.fst (ord C)) (dep C)

theorem get_ord (C : Plan m d s u) (x : Fin 2) :
    ∃ q, ord C q=.inl x := by
  let a : Fin (2*s+u) := ⟨x.val,by have := C.pairs; omega⟩
  refine ⟨(addr C).symm a,?_⟩
  unfold ord
  split
  · congr 1
    apply Fin.ext
    exact congrArg (fun i : Fin (2*s+u) => i.val) ((addr C).apply_symm_apply a)
  · rename_i h
    rw [Equiv.apply_symm_apply] at h
    exact (h x.isLt).elim

theorem get_dep (C : Plan m d s u) (j : Fin m) (hj : d≤j.val) :
    ∃ q, ord C q=.inr j := by
  let a : Fin (2*s+u) := ⟨j.val-d+2,by have := C.width;omega⟩
  refine ⟨(addr C).symm a,?_⟩
  unfold ord
  split
  · rename_i h
    rw [Equiv.apply_symm_apply] at h
    change j.val-d+2<2 at h
    omega
  · congr 1
    apply Fin.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    change j.val-d+2-2+d=j.val
    omega

def permute (q : Q s u) : T s u ↪ Q s u :=
  ⟨fun t => Equiv.swap q (.inl 0) (.inr t),
    fun _ _ e => Sum.inr.inj ((Equiv.swap _ _).injective e)⟩

theorem permute_safe (q : Q s u) (t : T s u) : permute q t ≠ q := by
  have e : Equiv.swap q (.inl 0) (.inl 0)=q := Equiv.swap_apply_right _ _
  intro h
  have := (Equiv.swap q (.inl 0)).injective
    (show Equiv.swap q (.inl 0) (.inr t)=Equiv.swap q (.inl 0) (.inl 0) from h.trans e.symm)
  simp at this

omit [NeZero m] in
theorem coord_bound {i j k : ℕ} (hi : i<k) (hj : j<d) : d*i+j<d*k := by
  have hc := Nat.mul_le_mul_left d hi
  change d*(i+1)≤d*k at hc
  rw [mul_add,mul_one] at hc
  omega

def pureSlot (C : Plan m d s u) (j : Fin d) : Fin m :=
  ⟨j.val, by have := C.pairs;have := C.width;omega⟩

def ownerColor (C : Plan m d s u) (j : Fin d) (x : Option (B s)) : Fin m :=
  ⟨d*(colIndex C x).val+j.val,(coord_bound (colIndex C x).isLt j.isLt).trans_le C.ownerBound⟩

theorem owner_inj (C : Plan m d s u) (j : Fin d) : Function.Injective (ownerColor C j) := by
  intro x y h
  have hd := C.pure
  have he := congrArg Fin.val h
  exact (colIndex C).injective (Fin.ext (Nat.eq_of_mul_eq_mul_left
    (by omega : 0<d) (Nat.add_right_cancel he)))

def sendIdx (C : Plan m d s u) (j : Fin d) (t : Fin u) : Fin (2*s+u) :=
  ⟨d*t.val+j.val,(coord_bound t.isLt j.isLt).trans_le C.sendBound⟩

theorem send_inj (C : Plan m d s u) (j : Fin d) : Function.Injective (sendIdx C j) := by
  intro x y h
  have hd := C.pure
  have he := congrArg Fin.val h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (Nat.add_right_cancel he))

theorem mark_owner (C : Plan m d s u) (j : Fin d) (x : Option (B s)) :
    dep C (ownerColor C j x) = .inr (pureSlot C j) := by
  apply congrArg Sum.inr
  apply Fin.ext
  change (d*(colIndex C x).val+j.val)%d=j.val
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem mark_send (C : Plan m d s u) (j : Fin d) (t : Fin u) :
    dep C (tint C ((addr C).symm (sendIdx C j t))) = .inr (pureSlot C j) := by
  apply congrArg Sum.inr
  apply Fin.ext
  change ((addr C) ((addr C).symm (sendIdx C j t))).val%d=j.val
  rw [Equiv.apply_symm_apply]
  change (d*t.val+j.val)%d=j.val
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

#print axioms mark_owner
#print axioms mark_send
#print axioms permute_safe
end
end RectangularH3.OneSided.Many.Fan.Uniform
